//! End-to-end pins for the ordering (`<`, `<=`, `>`, `>=`) of two `decimal`s
//! in temporal conditions: a policy set that orders two decimals validates,
//! two decimals compare by value, as Cedar's `lessThan` compares them, and a
//! `Long` ordered against a `decimal` is a type error.

use dogwood_language::{
    Authorizer, Decision, LoweredPolicySet, PolicySchema, ServiceSchema, Validator, parse_trace,
};

const SCHEMA: &str = r#"namespace Shop {
  entity Agent;
  entity Store;
  action "Order"  appliesTo { principal: [Agent], resource: [Store],
                              context: { input: { orderId: String, total: decimal, items: Long } } };
  action "Refund" appliesTo { principal: [Agent], resource: [Store],
                              context: { input: { orderId: String, amount: decimal, items: Long } } };
}"#;

fn lower(policy: &str) -> LoweredPolicySet {
    let schema = PolicySchema::from_cedarschema_str(SCHEMA).expect("schema parses");
    LoweredPolicySet::from_str(policy, &ServiceSchema::defaults(), &schema).expect("policy lowers")
}

/// Lower `policy` and validate it: its errors and warnings.
fn validate(policy: &str) -> (Vec<String>, Vec<String>) {
    let result = Validator::new().validate(&lower(policy));
    (
        result.validation_errors().map(|e| e.to_string()).collect(),
        result
            .validation_warnings()
            .map(|w| w.to_string())
            .collect(),
    )
}

/// The rule that forbids a refund when `condition` holds of an order made in
/// the last 24 hours, with its `total` and its item count `n`.
fn refund_rule(condition: &str) -> String {
    format!(
        r#"forbid (principal, action == Shop::Action::"Refund", resource)
when temporal {{
    exists (total: decimal). exists (n: Long). (
        formerly within 24h Shop::Action::"Order"::request{{
            input.orderId: context.input.orderId, input.total: total, input.items: n
        }}
        && {condition}
    )
}};"#
    )
}

fn event(ts: u64, action: &str, field: &str, value: &str) -> String {
    format!(
        r#"@{ts} scope(principal: Shop::Agent::"a1", resource: Shop::Store::"s1") request_context(input: {{ orderId: "o1", {field}: decimal("{value}"), items: 1 }}) Shop::Action::"{action}"::request(input: {{ orderId: "o1", {field}: decimal("{value}"), items: 1 }}, callerPrincipal: Shop::Agent::"a1", callerResource: Shop::Store::"s1", requestId: "r{ts}")"#
    )
}

/// The decision on a refund of `amount` after an order of `total`, under
/// `permit` all and the rule that forbids a refund `op` the total.
fn refund_decision(op: &str, total: &str, amount: &str) -> Decision {
    let policy = format!(
        "permit (principal, action, resource);\n{}",
        refund_rule(&format!("context.input.amount {op} total"))
    );
    let trace = format!(
        "{}\n{}",
        event(0, "Order", "total", total),
        event(60, "Refund", "amount", amount)
    );
    let mut authorizer = Authorizer::new(lower(&policy));
    let decisions: Vec<Decision> = parse_trace(&trace)
        .expect("trace parses")
        .iter()
        .filter_map(|e| authorizer.is_authorized(e))
        .map(|r| r.decision())
        .collect();
    assert_eq!(decisions.len(), 2, "two decision points");
    decisions[1]
}

#[test]
fn decimals_order_by_value() {
    use Decision::{Allow, Deny};
    // By value, not by text: "9.5" sorts after "10.25" as a string.
    assert_eq!(refund_decision(">", "10.25", "9.5"), Allow);
    assert_eq!(refund_decision("<", "10.25", "9.5"), Deny);
    // Two spellings of one value are equal for the ordering, as for `==`.
    assert_eq!(refund_decision(">", "50.00", "50.0"), Allow);
    assert_eq!(refund_decision(">=", "50.00", "50.0"), Deny);
    assert_eq!(refund_decision("<=", "50.00", "50.0"), Deny);
    // The smallest step Cedar holds, one ten-thousandth.
    assert_eq!(refund_decision(">", "50.0", "50.0001"), Deny);
    // Negative values.
    assert_eq!(refund_decision("<", "-0.25", "-0.5"), Deny);
    assert_eq!(refund_decision(">", "-0.25", "-0.5"), Allow);
}

#[test]
fn decimal_ordering_validates() {
    for op in ["<", "<=", ">", ">="] {
        let (errors, warnings) =
            validate(&refund_rule(&format!("context.input.amount {op} total")));
        assert!(errors.is_empty(), "`{op}`: unexpected errors: {errors:?}");
        assert!(
            warnings.is_empty(),
            "`{op}`: unexpected warnings: {warnings:?}"
        );
    }
}

#[test]
fn two_rules_and_two_decimal_orderings_validate() {
    let policy = format!(
        "{}\n{}",
        refund_rule(r#"context.input.amount > total && total > decimal("0.0")"#),
        refund_rule("context.input.amount <= total"),
    );
    let (errors, warnings) = validate(&policy);
    assert!(errors.is_empty(), "unexpected errors: {errors:?}");
    assert!(warnings.is_empty(), "unexpected warnings: {warnings:?}");
}

#[test]
fn decimal_ordering_in_a_macro_body_is_type_checked() {
    let with_macro = |call: &str| {
        format!(
            "def temporal more_than(?a, ?b) {{ ?a > ?b }};\n{}",
            refund_rule(call)
        )
    };

    let (errors, warnings) = validate(&with_macro("more_than(context.input.amount, total)"));
    assert!(errors.is_empty(), "unexpected errors: {errors:?}");
    assert!(warnings.is_empty(), "unexpected warnings: {warnings:?}");

    // The expanded body orders a `Long` against a `decimal`.
    let (errors, _) = validate(&with_macro("more_than(context.input.items, total)"));
    assert_eq!(errors.len(), 1, "one error, got: {errors:?}");
    assert!(
        errors[0].contains(
            "comparison requires operands of the same numeric type, got `int` and `decimal`"
        ),
        "{}",
        errors[0]
    );
}

#[test]
fn long_ordering_and_decimal_equality_validate() {
    let (errors, warnings) = validate(&refund_rule(
        "context.input.items > n && context.input.amount == total",
    ));
    assert!(errors.is_empty(), "unexpected errors: {errors:?}");
    assert!(warnings.is_empty(), "unexpected warnings: {warnings:?}");
}

#[test]
fn long_against_decimal_is_a_type_error() {
    let (errors, _) = validate(&refund_rule("context.input.items > total"));
    assert_eq!(errors.len(), 1, "one error, got: {errors:?}");
    assert!(
        errors[0].contains(
            "comparison requires operands of the same numeric type, got `int` and `decimal`"
        ),
        "{}",
        errors[0]
    );
}
