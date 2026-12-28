//! End to end: a reserved name followed by `(` is never a macro call.
//!
//! The temporal grammar's `call` rule refuses the reserved macro names, so
//! `tp(?t)` as a whole `def temporal` body is the built-in `tp` condition
//! (it was read as a call to a macro named `tp` and rejected as
//! macro-in-macro), and `decimal("…")` as a macro argument is a decimal
//! literal (it was read as a call to a macro named `decimal` and rejected
//! as an unknown macro). Each macro form must load, validate, and decide
//! exactly as the policy with the call written out by hand.

use dogwood_language::{
    Authorizer, Decision, LoweredPolicySet, PolicySchema, ServiceSchema, Validator, parse_trace,
};

/// Every policy below is a `permit` followed by a `forbid`; this is the
/// forbid's id (rules are numbered by position), so a test can check that
/// the forbid decided.
const FORBID_ID: &str = "policy_1";

/// Lower and validate `policy`, replay `trace`, and return each decision
/// with the ids of the rules that determined it.
fn replay(schema: &str, policy: &str, trace: &str) -> Vec<(Decision, Vec<String>)> {
    let schema = PolicySchema::from_cedarschema_str(schema).expect("schema parses");
    let service = ServiceSchema::defaults();
    let lowered = LoweredPolicySet::from_str(policy, &service, &schema)
        .unwrap_or_else(|e| panic!("policy lowers: {e}\n{policy}"));
    let result = Validator::new().validate(&lowered);
    assert!(
        result.validation_passed(),
        "policy validates: {result:?}\n{policy}"
    );
    let events = parse_trace(trace).expect("trace parses");
    let mut authorizer = Authorizer::new(lowered);
    events
        .iter()
        .filter_map(|e| authorizer.is_authorized(e))
        .map(|r| {
            let rules = r
                .diagnostics()
                .determining()
                .map(|p| p.id().to_string())
                .collect();
            (r.decision(), rules)
        })
        .collect()
}

/// One deny, determined by the `forbid`.
fn denied_by_the_forbid() -> Vec<(Decision, Vec<String>)> {
    vec![(Decision::Deny, vec![FORBID_ID.to_string()])]
}

// ─── A `def temporal` body that is only `tp(?t)` ─────────────────────

const LOGIN_SCHEMA: &str = r#"namespace App {
  type In = { user: String, n: Long };
  entity Gateway;
  entity User;
  action "Login" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: In }
  };
}"#;

const LOGIN_TRACE: &str = r#"@1 scope(principal: App::User::"alice", resource: App::Gateway::"gw") request_context(input: { user: "alice", n: 1 }) App::Action::"Login"::request(input: { user: "alice", n: 1 }, callerPrincipal: App::User::"alice", callerResource: App::Gateway::"gw", requestId: "r1")"#;

/// A permit and a forbid of `Login`; the forbid holds when `cond` does.
fn login_policy(defs: &str, cond: &str) -> String {
    format!(
        r#"{defs}
permit (principal, action == App::Action::"Login", resource);
forbid (principal, action == App::Action::"Login", resource)
when temporal {{ {cond} }};"#
    )
}

#[test]
fn tp_only_macro_body_decides_like_the_inlined_tp() {
    let inlined = login_policy("", "exists (t: Timepoint). formerly within 5s tp(t)");
    assert_eq!(
        replay(LOGIN_SCHEMA, &inlined, LOGIN_TRACE),
        denied_by_the_forbid()
    );

    for body in ["tp(?t)", "(tp(?t))"] {
        let policy = login_policy(
            &format!("def temporal at(?t) {{ {body} }};"),
            "exists (t: Timepoint). formerly within 5s at(t)",
        );
        assert_eq!(
            replay(LOGIN_SCHEMA, &policy, LOGIN_TRACE),
            denied_by_the_forbid(),
            "body `{body}`"
        );
    }
}

// ─── A `decimal("…")` literal as a macro argument ────────────────────

const PAY_SCHEMA: &str = r#"namespace App {
  type In = { user: String, amt: decimal };
  entity Gateway;
  entity User;
  action "Pay" appliesTo {
    principal: [User], resource: [Gateway],
    context: { input: In }
  };
}"#;

const PAY_TRACE: &str = r#"@1 scope(principal: App::User::"alice", resource: App::Gateway::"gw") request_context(input: { user: "alice", amt: decimal("1.5") }) App::Action::"Pay"::request(input: { user: "alice", amt: decimal("1.5") }, callerPrincipal: App::User::"alice", callerResource: App::Gateway::"gw", requestId: "r1")"#;

const PAID: &str = r#"def temporal paid(?a) { App::Action::"Pay"::request{ input.amt: ?a } };"#;

/// A permit and a forbid of everything; the forbid holds when `cond` does.
fn pay_policy(defs: &str, cond: &str) -> String {
    format!(
        r#"{defs}
permit (principal, action, resource);
forbid (principal, action, resource)
when temporal {{ {cond} }};"#
    )
}

#[test]
fn decimal_literal_argument_decides_like_the_inlined_literal() {
    let inlined = pay_policy(
        "",
        r#"formerly within 5s App::Action::"Pay"::request{ input.amt: decimal("1.50") }"#,
    );
    assert_eq!(replay(PAY_SCHEMA, &inlined, PAY_TRACE), denied_by_the_forbid());

    // The control from the issue: a non-literal argument, which always
    // worked.
    let control = pay_policy(PAID, "formerly within 5s paid(context.input.amt)");
    assert_eq!(replay(PAY_SCHEMA, &control, PAY_TRACE), denied_by_the_forbid());

    for arg in [r#"decimal("1.50")"#, r#"decimal ("1.50")"#] {
        let policy = pay_policy(PAID, &format!("formerly within 5s paid({arg})"));
        assert_eq!(
            replay(PAY_SCHEMA, &policy, PAY_TRACE),
            denied_by_the_forbid(),
            "argument `{arg}`"
        );
    }
}

#[test]
fn decimal_literal_argument_that_does_not_match_permits() {
    // The literal is compared, not ignored: a different amount leaves the
    // forbid false, so the permit decides.
    let policy = pay_policy(PAID, r#"formerly within 5s paid(decimal("2.00"))"#);
    let decisions = replay(PAY_SCHEMA, &policy, PAY_TRACE);
    assert_eq!(decisions.len(), 1);
    assert_eq!(decisions[0].0, Decision::Allow, "{decisions:?}");
}
