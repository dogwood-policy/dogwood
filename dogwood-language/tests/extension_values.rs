//! Cedar's `datetime`, `duration`, and `ipaddr` values in an event's request
//! context reach Cedar as those values. The request's conformance check asks
//! Cedar whether it accepts an extension value's argument, so a malformed one
//! denies the decision as a nonconforming request.

use dogwood_language::{
    Authorizer, Decision, Event, LoweredPolicySet, PolicySchema, ProviderDeclarations, Response,
    ServiceSchema, Value,
};

const SCHEMA: &str = r#"
namespace Drupe {
  type LoginInput = { user: String };
  type Escape = { __extn: { fn: String, arg: String } };
  type ReadInput = {
    user: String, note?: String,
    addr?: ipaddr, wait?: duration, amount?: decimal, times?: Set<datetime>,
    tag?: Escape,
    outer?: { __extn: { fn: String, arg: String }, other: Long },
    inner?: { __extn: { fn: String, arg: String, extra: Long } },
    num?: { __extn: { fn: String, arg: Long } },
    multi?: { __extn: { fn: String, args: Set<datetime> } }
  };
  entity Gateway;
  entity Bot;
  entity OAuthUser = { id: String, level: Long };
  action "Login" appliesTo {
    principal: [OAuthUser], resource: [Gateway], context: { input: LoginInput }
  };
  action "Read" appliesTo {
    principal: [OAuthUser], resource: [Gateway],
    context: { input: ReadInput, system: { now: datetime } }
  };
}
"#;

fn lower_with(policy: &str, service: &ServiceSchema) -> LoweredPolicySet {
    let schema = PolicySchema::from_cedarschema_str(SCHEMA).expect("action schema builds");
    LoweredPolicySet::from_str(policy, service, &schema).expect("policy lowers")
}

fn authorizer(policy: &str) -> Authorizer {
    Authorizer::new(lower_with(policy, &ServiceSchema::defaults()))
}

fn string(s: &str) -> Value {
    Value::String(s.to_string())
}

fn now() -> Value {
    Value::extension("datetime", "2024-01-01T00:00:00Z")
}

/// A conforming `Read` request by `user`.
fn read(ts: i64, user: &str) -> Event {
    Event::builder("Drupe::Action::Read", "request")
        .timestamp(ts)
        .principal(&format!("Drupe::OAuthUser::\"{user}\""))
        .resource("Drupe::Gateway::\"gw\"")
        .field("input", "user", string(user))
        .request_context("input", "user", string(user))
        .request_context("system", "now", now())
        .build()
}

fn decide(authorizer: &mut Authorizer, event: &Event) -> Response {
    authorizer
        .is_authorized(event)
        .expect("a decision event decides")
}

fn errors(response: &Response) -> Vec<String> {
    response
        .diagnostics()
        .errors()
        .map(str::to_string)
        .collect()
}

/// A record value with these members.
fn record<const N: usize>(members: [(&str, Value); N]) -> Value {
    Value::Object(
        members
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

/// Assert `response` denies with exactly one error, which starts with `prefix`
/// and contains `detail`.
fn assert_denied_by_one_error(response: &Response, prefix: &str, detail: &str) {
    let errors = errors(response);
    assert_eq!(response.decision(), Decision::Deny, "{errors:?}");
    assert!(
        errors.len() == 1 && errors[0].starts_with(prefix) && errors[0].contains(detail),
        "expected one error `{prefix} … {detail} …`, got {errors:?}"
    );
}

/// What Cedar's own error says of a `datetime` argument it does not accept.
const CEDAR_DATETIME_ERROR: &str = "`datetime` extension function";

/// What a decision's error starts with when its request context does not
/// conform to the action schema, a malformed extension argument included.
const NONCONFORMING: &str = "nonconforming request:";

/// The conformance check's text for an extension value whose argument Cedar
/// does not accept: `f("arg")` is not a `ty` Cedar accepts.
fn not_accepted(function: &str, arg: &str, ty: &str) -> String {
    format!("is `{function}(\"{arg}\")`, which is not a `{ty}` Cedar accepts")
}

/// The decisions a trace's decision events get, with their errors.
fn replay(a: &mut Authorizer, trace: &str) -> Vec<(Decision, Vec<String>)> {
    dogwood_language::parse_trace(trace)
        .expect("trace parses")
        .iter()
        .filter_map(|event| a.is_authorized(event))
        .map(|response| (response.decision(), errors(&response)))
        .collect()
}

/// A `Drupe::Action::"Read"` trace line by alice whose request context and
/// logged input are `input` and whose request context also holds `system`.
fn read_line(ts: i64, input: &str, system: &str) -> String {
    format!(
        "@{ts} scope(principal: Drupe::OAuthUser::\"alice\", resource: Drupe::Gateway::\"gw\") \
         request_context(input: {input}, system: {system}) \
         Drupe::Action::\"Read\"::request(input: {input}, \
         callerPrincipal: Drupe::OAuthUser::\"alice\", callerResource: Drupe::Gateway::\"gw\", \
         requestId: \"r{ts}\")"
    )
}

#[test]
fn a_datetime_in_the_context_conforms_and_reaches_cedar() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { context.system.now > datetime("2020-01-01T00:00:00Z") };
"#;
    let at = |time: &str| {
        read(0, "alice")
            .into_builder()
            .request_context("system", "now", Value::extension("datetime", time))
            .build()
    };
    let mut a = authorizer(policy);
    let response = decide(&mut a, &at("2024-01-01T00:00:00Z"));
    assert_eq!(
        response.decision(),
        Decision::Allow,
        "{:?}",
        errors(&response)
    );
    let response = decide(&mut a, &at("2010-01-01T00:00:00Z"));
    assert_eq!(response.decision(), Decision::Deny);
    assert!(errors(&response).is_empty());
    // Cedar does not accept the argument, so the request does not conform:
    // the decision denies, with the conformance error.
    let response = decide(&mut a, &at("yesterday"));
    assert_denied_by_one_error(
        &response,
        NONCONFORMING,
        &not_accepted("datetime", "yesterday", "datetime"),
    );
}

/// Each extension type the escape carries reaches Cedar as its value, and a
/// value written as a string does not: Cedar compares it as a string.
#[test]
fn an_ipaddr_and_a_duration_in_the_context_reach_cedar() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when {
    context.system.now > datetime("2020-01-01T00:00:00Z") &&
    context.input.addr.isInRange(ip("10.0.0.0/8")) &&
    context.input.wait < duration("2h")
};
"#;
    let event = |addr: Value, wait: Value| {
        read(0, "alice")
            .into_builder()
            .request_context("input", "addr", addr)
            .request_context("input", "wait", wait)
            .build()
    };
    let mut a = authorizer(policy);
    let response = decide(
        &mut a,
        &event(
            Value::extension("ip", "10.1.2.3"),
            Value::extension("duration", "1h"),
        ),
    );
    assert_eq!(
        response.decision(),
        Decision::Allow,
        "{:?}",
        errors(&response)
    );
    let response = decide(
        &mut a,
        &event(
            Value::extension("ip", "192.168.0.1"),
            Value::extension("duration", "1h"),
        ),
    );
    assert_eq!(response.decision(), Decision::Deny);
    assert!(errors(&response).is_empty(), "{:?}", errors(&response));
    // The duration comparison goes the right way: an in-range address with a
    // wait past the bound denies, with no error.
    let response = decide(
        &mut a,
        &event(
            Value::extension("ip", "10.1.2.3"),
            Value::extension("duration", "3h"),
        ),
    );
    assert_eq!(response.decision(), Decision::Deny);
    assert!(errors(&response).is_empty(), "{:?}", errors(&response));
    // The same values as strings do not conform to the declared types.
    let response = decide(&mut a, &event(string("10.1.2.3"), string("1h")));
    assert_denied_by_one_error(
        &response,
        NONCONFORMING,
        "is a String, but its declared type is `ipaddr`",
    );
    // An argument Cedar does not accept denies the decision as a nonconforming
    // request, as for a `datetime`.
    let response = decide(
        &mut a,
        &event(
            Value::extension("ip", "not-an-ip"),
            Value::extension("duration", "1h"),
        ),
    );
    assert_denied_by_one_error(
        &response,
        NONCONFORMING,
        &not_accepted("ip", "not-an-ip", "ipaddr"),
    );
    let response = decide(
        &mut a,
        &event(
            Value::extension("ip", "10.1.2.3"),
            Value::extension("duration", "1x"),
        ),
    );
    assert_denied_by_one_error(
        &response,
        NONCONFORMING,
        &not_accepted("duration", "1x", "duration"),
    );
}

/// A record only shaped like Cedar's escape is an ordinary record: the escape
/// is exactly one `__extn` member holding exactly a string `fn` and a string
/// `arg`. Each record below misses one of those, so a policy reading it as a
/// record decides without error. Cedar's multi-argument escape
/// (`{"fn": "offset", "args": [...]}`) is not read as an extension value
/// either. Each shape is in its own attribute, which the schema declares as
/// that record.
#[test]
fn a_record_only_shaped_like_an_escape_is_an_ordinary_record() {
    let escape = |extra: Option<(&str, Value)>| {
        let mut inner = vec![
            ("fn", string("datetime")),
            ("arg", string("2024-01-01T00:00:00Z")),
        ];
        inner.extend(extra);
        Value::Object(inner.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    };
    let shapes = [
        (
            "an extra outer member",
            "outer",
            record([("__extn", escape(None)), ("other", Value::Int(1))]),
        ),
        (
            "an extra inner member",
            "inner",
            record([("__extn", escape(Some(("extra", Value::Int(1)))))]),
        ),
        (
            "an `arg` that is not a string",
            "num",
            record([(
                "__extn",
                record([("fn", string("datetime")), ("arg", Value::Int(5))]),
            )]),
        ),
        (
            "the multi-argument form",
            "multi",
            record([(
                "__extn",
                record([
                    ("fn", string("offset")),
                    (
                        "args",
                        Value::Array(vec![
                            Value::extension("datetime", "2024-01-01T00:00:00Z"),
                            Value::extension("datetime", "2024-01-02T00:00:00Z"),
                        ]),
                    ),
                ]),
            )]),
        ),
    ];
    for (shape, attribute, tag) in shapes {
        let policy = format!(
            "permit (principal, action == Drupe::Action::\"Read\", resource)\n\
             when {{ context.input.{attribute}.__extn has fn }};"
        );
        let event = read(0, "alice")
            .into_builder()
            .request_context("input", attribute, tag)
            .build();
        let response = decide(&mut authorizer(&policy), &event);
        assert_eq!(
            (response.decision(), errors(&response)),
            (Decision::Allow, vec![]),
            "{shape}"
        );
    }
}

/// A decimal written as Cedar's escape in code, not parsed from a trace, is not
/// a decimal to the conformance check, which takes a `decimal` attribute only as
/// `Value::Decimal` (what `Value::extension("decimal", …)` builds): the request
/// does not conform. Built with `Value::extension`, the same decimal decides.
#[test]
fn a_decimal_escape_built_in_code_does_not_conform() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { context.input.amount.lessThan(decimal("2.00")) };
"#;
    let amount = |arg: &str| {
        let escape = record([(
            "__extn",
            record([("fn", string("decimal")), ("arg", string(arg))]),
        )]);
        read(0, "alice")
            .into_builder()
            .request_context("input", "amount", escape)
            .build()
    };
    let mut a = authorizer(policy);
    let response = decide(&mut a, &amount("1.50"));
    assert_denied_by_one_error(
        &response,
        NONCONFORMING,
        "`input.amount` is `decimal(\"1.50\")`, but its declared type is `decimal`",
    );
    let built = |arg: &str| {
        read(0, "alice")
            .into_builder()
            .request_context("input", "amount", Value::extension("decimal", arg))
            .build()
    };
    let response = decide(&mut a, &built("1.50"));
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Allow, vec![])
    );
    let response = decide(&mut a, &built("2.50"));
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Deny, vec![])
    );
}

/// The members of a set are built one by one, so a set of extension values is
/// a set of those values: in the request context, in a trace, and in an entity
/// attribute (below, `a_set_of_datetimes_on_an_entity_reaches_cedar`).
#[test]
fn a_set_of_extension_values_reaches_cedar() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { context.input.times.contains(datetime("2024-01-01T00:00:00Z")) };
"#;
    let times = |args: [&str; 2]| {
        Value::Array(
            args.iter()
                .map(|arg| Value::extension("datetime", arg))
                .collect(),
        )
    };
    let in_context = |times: Value| {
        read(0, "alice")
            .into_builder()
            .request_context("input", "times", times)
            .build()
    };
    let mut a = authorizer(policy);
    let response = decide(
        &mut a,
        &in_context(times(["2023-01-01T00:00:00Z", "2024-01-01T00:00:00Z"])),
    );
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Allow, vec![])
    );
    let response = decide(
        &mut a,
        &in_context(times(["2023-01-01T00:00:00Z", "2025-01-01T00:00:00Z"])),
    );
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Deny, vec![])
    );
    let now = r#"{ now: datetime("2024-01-01T00:00:00Z") }"#;
    let trace = [
        read_line(
            1,
            r#"{ user: "alice", times: [datetime("2023-01-01T00:00:00Z"), datetime("2024-01-01T00:00:00Z")] }"#,
            now,
        ),
        read_line(
            2,
            r#"{ user: "alice", times: [datetime("2023-01-01T00:00:00Z"), datetime("2025-01-01T00:00:00Z")] }"#,
            now,
        ),
    ]
    .join("\n");
    assert_eq!(
        replay(&mut authorizer(policy), &trace),
        vec![(Decision::Allow, vec![]), (Decision::Deny, vec![])]
    );
}

/// A record shaped like the escape whose function is not one of Cedar's
/// extensions stays an ordinary record.
#[test]
fn an_escape_of_an_unknown_function_is_an_ordinary_record() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { context.input.tag.__extn.fn == "colour" };
"#;
    let event = read(0, "alice")
        .into_builder()
        .request_context("input", "tag", Value::extension("colour", "red"))
        .build();
    let response = decide(&mut authorizer(policy), &event);
    assert_eq!(
        response.decision(),
        Decision::Allow,
        "{:?}",
        errors(&response)
    );
}

/// The service's path: a Cedar request, lifted with `Event::from_request`, then
/// decided again. Each of the three extension types survives the round trip,
/// and an out-of-range datetime denies with no error, so the allow is not
/// vacuous.
#[test]
fn an_event_lifted_from_a_cedar_request_carries_its_datetime() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when {
    context.system.now > datetime("2020-01-01T00:00:00Z") &&
    context.input.addr.isInRange(ip("10.0.0.0/8")) &&
    context.input.wait < duration("2h")
};
"#;
    let lifted = |now: &str| {
        let context = cedar_policy::Context::from_json_value(
            serde_json::json!({
                "input": {
                    "user": "alice",
                    "addr": { "__extn": { "fn": "ip", "arg": "10.1.2.3" } },
                    "wait": { "__extn": { "fn": "duration", "arg": "1h" } },
                },
                "system": { "now": { "__extn": { "fn": "datetime", "arg": now } } },
            }),
            None,
        )
        .expect("context builds");
        let request = cedar_policy::Request::new(
            r#"Drupe::OAuthUser::"alice""#.parse().expect("uid"),
            r#"Drupe::Action::"Read""#.parse().expect("uid"),
            r#"Drupe::Gateway::"gw""#.parse().expect("uid"),
            context,
            None,
        )
        .expect("request builds");
        Event::from_request(&request).expect("event lifts")
    };
    let mut a = authorizer(policy);
    let response = decide(&mut a, &lifted("2024-01-01T00:00:00Z"));
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Allow, vec![])
    );
    let response = decide(&mut a, &lifted("2010-01-01T00:00:00Z"));
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Deny, vec![])
    );
}

/// The same schema with a `datetime` attribute on the principal.
const ENTITY_SCHEMA: &str = r#"
namespace Drupe {
  type ReadInput = { user: String, note?: String };
  entity Gateway;
  entity OAuthUser = { id: String, level: Long, since?: datetime, stamps?: Set<datetime> };
  action "Read" appliesTo {
    principal: [OAuthUser], resource: [Gateway],
    context: { input: ReadInput, system: { now: datetime } }
  };
}
"#;

/// An entity attribute is built by the same mapping as the context: a
/// `datetime` attribute reaches Cedar as a `datetime`.
#[test]
fn a_datetime_entity_attribute_reaches_cedar() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { principal has since && principal.since < datetime("2020-01-01T00:00:00Z") };
"#;
    let schema = PolicySchema::from_cedarschema_str(ENTITY_SCHEMA).expect("action schema builds");
    let lowered = LoweredPolicySet::from_str(policy, &ServiceSchema::defaults(), &schema)
        .expect("policy lowers");
    let mut a = Authorizer::new(lowered);
    let since = |time: &str| {
        read(0, "alice")
            .into_builder()
            .entity(
                "Drupe::OAuthUser::\"alice\"",
                [
                    ("id", string("alice")),
                    ("level", Value::Int(1)),
                    ("since", Value::extension("datetime", time)),
                ],
            )
            .build()
    };
    let response = decide(&mut a, &since("2019-01-01T00:00:00Z"));
    assert_eq!(
        response.decision(),
        Decision::Allow,
        "{:?}",
        errors(&response)
    );
    let response = decide(&mut a, &since("2021-01-01T00:00:00Z"));
    assert_eq!(response.decision(), Decision::Deny);
    assert!(errors(&response).is_empty(), "{:?}", errors(&response));
    // An argument Cedar does not accept fails the entity build, so the whole
    // decision denies with Cedar's error. A malformed value on an entity denies
    // every decision that supplies that entity, not only one request.
    let response = decide(&mut a, &since("yesterday"));
    assert_denied_by_one_error(&response, ENTITY_BUILD_ERROR, CEDAR_DATETIME_ERROR);
}

/// What a decision's error starts with when an entity attribute's extension
/// argument is one Cedar does not accept: the entity is not built, before the
/// entity store's schema check.
const ENTITY_BUILD_ERROR: &str = "entity attribute: in attribute `since`";

/// A set attribute of extension values on an entity is a set of those values.
#[test]
fn a_set_of_datetimes_on_an_entity_reaches_cedar() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { principal has stamps && principal.stamps.contains(datetime("2024-01-01T00:00:00Z")) };
"#;
    let schema = PolicySchema::from_cedarschema_str(ENTITY_SCHEMA).expect("action schema builds");
    let lowered = LoweredPolicySet::from_str(policy, &ServiceSchema::defaults(), &schema)
        .expect("policy lowers");
    let mut a = Authorizer::new(lowered);
    let stamps = |args: [&str; 2]| {
        read(0, "alice")
            .into_builder()
            .entity(
                "Drupe::OAuthUser::\"alice\"",
                [
                    ("id", string("alice")),
                    ("level", Value::Int(1)),
                    (
                        "stamps",
                        Value::Array(
                            args.iter()
                                .map(|arg| Value::extension("datetime", arg))
                                .collect(),
                        ),
                    ),
                ],
            )
            .build()
    };
    let response = decide(
        &mut a,
        &stamps(["2023-01-01T00:00:00Z", "2024-01-01T00:00:00Z"]),
    );
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Allow, vec![])
    );
    let response = decide(
        &mut a,
        &stamps(["2023-01-01T00:00:00Z", "2025-01-01T00:00:00Z"]),
    );
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Deny, vec![])
    );
}

/// A trace that writes a `datetime` as Cedar does replays it as that value.
#[test]
fn a_trace_replays_its_datetime_values() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { context.system.now > datetime("2020-01-01T00:00:00Z") };
"#;
    let line = |ts: i64, time: &str| {
        format!(
            "@{ts} scope(principal: Drupe::OAuthUser::\"alice\", resource: Drupe::Gateway::\"gw\") \
             request_context(input: {{ user: \"alice\" }}, system: {{ now: datetime(\"{time}\") }}) \
             Drupe::Action::\"Read\"::request(input: {{ user: \"alice\" }}, \
             callerPrincipal: Drupe::OAuthUser::\"alice\", callerResource: Drupe::Gateway::\"gw\", \
             requestId: \"r{ts}\")"
        )
    };
    let trace = format!(
        "{}\n{}",
        line(1, "2024-01-01T00:00:00Z"),
        line(2, "2010-01-01T00:00:00Z")
    );
    let mut a = authorizer(policy);
    let mut decided = Vec::new();
    for event in &dogwood_language::parse_trace(&trace).expect("trace parses") {
        if let Some(response) = a.is_authorized(event) {
            decided.push((response.decision(), errors(&response)));
        }
    }
    assert_eq!(
        decided,
        vec![(Decision::Allow, vec![]), (Decision::Deny, vec![])]
    );
}

/// Cedar names the IP constructor `ip`; `ipaddr` is the type, and Cedar's JSON
/// has no `ipaddr` function. A record whose escape names `ipaddr` is therefore
/// an ordinary record, as Cedar would not read it as an IP either.
#[test]
fn an_escape_naming_the_ipaddr_type_is_an_ordinary_record() {
    let cedar = cedar_policy::Context::from_json_value(
        serde_json::json!({ "a": { "__extn": { "fn": "ipaddr", "arg": "10.0.0.1" } } }),
        None,
    );
    assert!(cedar.is_err(), "Cedar has no `ipaddr` function");
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when { context.input.tag.__extn.fn == "ipaddr" };
"#;
    let event = read(0, "alice")
        .into_builder()
        .request_context("input", "tag", Value::extension("ipaddr", "10.0.0.1"))
        .build();
    let response = decide(&mut authorizer(policy), &event);
    assert_eq!(
        response.decision(),
        Decision::Allow,
        "{:?}",
        errors(&response)
    );
}

/// A provider argument read from a trace value is that value: a script given a
/// `datetime("…")` receives Cedar's escape as a map, `{__extn: {fn, arg}}`, and
/// one given a `decimal("…")` a decimal. A plain string is a string. Each
/// value is replayed against a schema that declares `document` with its type,
/// so the event conforms.
#[test]
fn a_provider_reading_a_trace_extension_value_receives_that_value() {
    const PROVIDERS: &str = r#"
{
  "availableProviders": {
    "Shape::Of": {
      "argumentTypes": [ { "paramType": "string" } ],
      "outputType": {
        "paramType": "record",
        "fields": { "kind": { "paramType": "string" }, "function": { "paramType": "string" } },
        "required": ["kind", "function"]
      },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(doc) { if type_of(doc) == \"map\" { #{ kind: \"map\", function: doc[\"__extn\"][\"fn\"] } } else { #{ kind: type_of(doc), function: \"\" } } }"
      }
    }
  }
}
"#;
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when guardrails { Shape::Of(context.input.document).kind == "map" && Shape::Of(context.input.document).function == "datetime" };
permit (principal, action == Drupe::Action::"Read", resource)
when guardrails { Shape::Of(context.input.document).kind == "decimal" };
permit (principal, action == Drupe::Action::"Read", resource)
when guardrails { Shape::Of(context.input.document).kind == "string" };
"#;
    let authorizer = |ty: &str| {
        let decls = ProviderDeclarations::from_json(PROVIDERS).expect("providers parse");
        let service = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("schema builds");
        let schema = PolicySchema::from_cedarschema_str(&format!(
            "namespace Drupe {{ entity Gateway; entity OAuthUser = {{ id: String }}; \
             action \"Read\" appliesTo {{ principal: [OAuthUser], resource: [Gateway], \
             context: {{ input: {{ document: {ty} }} }} }}; }}"
        ))
        .expect("action schema builds");
        Authorizer::new(
            LoweredPolicySet::from_str(policy, &service, &schema).expect("policy lowers"),
        )
    };
    let line = |ts: i64, document: &str| {
        format!(
            "@{ts} scope(principal: Drupe::OAuthUser::\"alice\", resource: Drupe::Gateway::\"gw\") \
             request_context(input: {{ document: {document} }}) \
             Drupe::Action::\"Read\"::request(input: {{ document: {document} }}, \
             callerPrincipal: Drupe::OAuthUser::\"alice\", callerResource: Drupe::Gateway::\"gw\", \
             requestId: \"r{ts}\")"
        )
    };
    let mut decided = Vec::new();
    for (ts, ty, document) in [
        (1, "datetime", "datetime(\"2024-01-01T00:00:00Z\")"),
        (2, "decimal", "decimal(\"1.50\")"),
        (3, "String", "\"plain\""),
    ] {
        let mut a = authorizer(ty);
        let trace = line(ts, document);
        let events = dogwood_language::parse_trace(&trace).expect("trace parses");
        if let Some(response) = a.is_authorized(&events[0]) {
            assert!(errors(&response).is_empty(), "{:?}", errors(&response));
            decided.push(
                response
                    .diagnostics()
                    .reason()
                    .map(|r| r.rule_index)
                    .collect::<Vec<_>>(),
            );
        }
    }
    // Each event is allowed by exactly the rule for its kind: 0 (a datetime
    // escape map), 1 (a decimal), 2 (a string).
    assert_eq!(decided, vec![vec![0], vec![1], vec![2]]);
}

/// A trace that writes an `ip` and a `duration` as Cedar does replays them as
/// those values, and each comparison goes both ways. An empty argument,
/// `datetime("")`, is an extension value Cedar does not accept: the decision
/// denies as a nonconforming request.
#[test]
fn a_trace_replays_its_ip_and_duration_values() {
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when {
    context.system.now > datetime("2020-01-01T00:00:00Z") &&
    context.input.addr.isInRange(ip("10.0.0.0/8")) &&
    context.input.wait < duration("2h")
};
"#;
    let now = r#"{ now: datetime("2024-01-01T00:00:00Z") }"#;
    let input = |addr: &str, wait: &str| {
        format!(r#"{{ user: "alice", addr: ip("{addr}"), wait: duration("{wait}") }}"#)
    };
    let trace = [
        read_line(1, &input("10.1.2.3", "1h"), now),
        read_line(2, &input("192.168.0.1", "1h"), now),
        read_line(3, &input("10.1.2.3", "3h"), now),
        read_line(4, &input("10.1.2.3", "1h"), r#"{ now: datetime("") }"#),
    ]
    .join("\n");
    let decided = replay(&mut authorizer(policy), &trace);
    assert_eq!(
        decided[..3],
        [
            (Decision::Allow, vec![]),
            (Decision::Deny, vec![]),
            (Decision::Deny, vec![])
        ]
    );
    let (decision, errors) = &decided[3];
    let detail = not_accepted("datetime", "", "datetime");
    assert!(
        *decision == Decision::Deny
            && errors.len() == 1
            && errors[0].starts_with(NONCONFORMING)
            && errors[0].contains(&detail),
        "expected one `{NONCONFORMING} … {detail}` error, got {decision:?} {errors:?}"
    );
}

/// A provider's output is built into the Cedar context by the same mapping:
/// a script that returns Cedar's escape for a `datetime` gives Cedar that
/// datetime. A declaration has no `datetime` type, so the output declares the
/// escape's record shape. An argument Cedar does not accept denies the
/// decision with Cedar's error, as in the request context.
#[test]
fn a_provider_output_extension_value_reaches_cedar() {
    const SCHEMA: &str = r#"
namespace Drupe {
  type ReadInput = { document: String };
  entity Gateway;
  entity OAuthUser = { id: String };
  action "Read" appliesTo {
    principal: [OAuthUser], resource: [Gateway], context: { input: ReadInput }
  };
}
"#;
    // `fn` is a Rhai keyword, so the script sets that member by index.
    const PROVIDERS: &str = r#"
{
  "availableProviders": {
    "Clock::At": {
      "argumentTypes": [ { "paramType": "string" } ],
      "outputType": {
        "paramType": "record",
        "fields": {
          "at": {
            "paramType": "record",
            "fields": {
              "__extn": {
                "paramType": "record",
                "fields": { "fn": { "paramType": "string" }, "arg": { "paramType": "string" } },
                "required": ["fn", "arg"]
              }
            },
            "required": ["__extn"]
          }
        },
        "required": ["at"]
      },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(doc) { let e = #{ arg: doc }; e[\"fn\"] = \"datetime\"; let at = #{}; at[\"__extn\"] = e; #{ at: at } }"
      }
    }
  }
}
"#;
    let policy = r#"
permit (principal, action == Drupe::Action::"Read", resource)
when guardrails { Clock::At(context.input.document).at > datetime("2020-01-01T00:00:00Z") };
"#;
    let decls = ProviderDeclarations::from_json(PROVIDERS).expect("providers parse");
    let service = ServiceSchema::builder()
        .providers(decls)
        .build()
        .expect("schema builds");
    let schema = PolicySchema::from_cedarschema_str(SCHEMA).expect("action schema builds");
    let lowered = LoweredPolicySet::from_str(policy, &service, &schema).expect("policy lowers");
    let mut a = Authorizer::new(lowered);
    let read_at = |document: &str| {
        Event::builder("Drupe::Action::Read", "request")
            .timestamp(0)
            .principal("Drupe::OAuthUser::\"alice\"")
            .resource("Drupe::Gateway::\"gw\"")
            .field("input", "document", string(document))
            .request_context("input", "document", string(document))
            .build()
    };
    let response = decide(&mut a, &read_at("2024-01-01T00:00:00Z"));
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Allow, vec![])
    );
    let response = decide(&mut a, &read_at("2010-01-01T00:00:00Z"));
    assert_eq!(
        (response.decision(), errors(&response)),
        (Decision::Deny, vec![])
    );
    let response = decide(&mut a, &read_at("yesterday"));
    assert_denied_by_one_error(&response, "context build:", CEDAR_DATETIME_ERROR);
}

/// Temporal matching reads a trace's extension values as those values too. A
/// trace `decimal("1.50")` is the decimal `1.50`, so a temporal decimal literal
/// matches it (and `decimal("1.5")`, the same decimal).
#[test]
fn a_trace_decimal_matches_a_temporal_decimal_literal() {
    const SCHEMA: &str = r#"
namespace Bank {
  entity User;
  entity Account;
  action "Refund" appliesTo {
    principal: [User], resource: [Account], context: { input: { amount: decimal } }
  };
  action "Withdraw" appliesTo {
    principal: [User], resource: [Account], context: { input: { amount: decimal } }
  };
}
"#;
    let policy = r#"
permit (principal, action == Bank::Action::"Withdraw", resource);
forbid (principal, action == Bank::Action::"Withdraw", resource)
when temporal {
  formerly within 1h Bank::Action::"Refund"::request{ input.amount: decimal("1.50") }
};
"#;
    let schema = PolicySchema::from_cedarschema_str(SCHEMA).expect("action schema builds");
    let lowered = || {
        LoweredPolicySet::from_str(policy, &ServiceSchema::defaults(), &schema)
            .expect("policy lowers")
    };
    let line = |ts: i64, action: &str, amount: &str| {
        format!(
            "@{ts} scope(principal: Bank::User::\"u\", resource: Bank::Account::\"a\") \
             request_context(input: {{ amount: {amount} }}) \
             Bank::Action::\"{action}\"::request(input: {{ amount: {amount} }}, \
             callerPrincipal: Bank::User::\"u\", callerResource: Bank::Account::\"a\", \
             requestId: \"r{ts}\")"
        )
    };
    for refund in [r#"decimal("1.50")"#, r#"decimal("1.5")"#] {
        let trace = [
            line(0, "Refund", refund),
            line(5, "Withdraw", r#"decimal("9.00")"#),
        ]
        .join("\n");
        let decided = replay(&mut Authorizer::new(lowered()), &trace);
        // The Refund is a request too, and the permit is only on Withdraw.
        assert_eq!(
            decided.last(),
            Some(&(Decision::Deny, vec![])),
            "Refund {refund}: {decided:?}"
        );
    }
}

/// A trace `datetime("…")` and the same datetime built with
/// `Value::extension` are one value in a temporal correlation. Temporal
/// equality compares an extension value's text, unlike Cedar, which compares
/// the instant: `…00Z` and `…00.000Z` are equal in a Cedar condition and
/// different here.
#[test]
fn a_trace_datetime_equals_one_built_in_code_in_a_temporal_correlation() {
    const SCHEMA: &str = r#"
namespace Drupe {
  entity Gateway;
  entity OAuthUser = { id: String };
  action "Submit" appliesTo {
    principal: [OAuthUser], resource: [Gateway], context: { input: { at: datetime } }
  };
  action "Approve" appliesTo {
    principal: [OAuthUser], resource: [Gateway], context: { input: { at: datetime } }
  };
}
"#;
    let policy = r#"
permit (principal, action == Drupe::Action::"Approve", resource)
when temporal {
  formerly within 1h Drupe::Action::"Submit"::request{ input.at: context.input.at }
};
"#;
    let schema = PolicySchema::from_cedarschema_str(SCHEMA).expect("action schema builds");
    let lowered = || {
        LoweredPolicySet::from_str(policy, &ServiceSchema::defaults(), &schema)
            .expect("policy lowers")
    };
    let submit = "@0 scope(principal: Drupe::OAuthUser::\"alice\", resource: Drupe::Gateway::\"gw\") \
         request_context(input: { at: datetime(\"2024-01-01T00:00:00Z\") }) \
         Drupe::Action::\"Submit\"::request(input: { at: datetime(\"2024-01-01T00:00:00Z\") }, \
         callerPrincipal: Drupe::OAuthUser::\"alice\", callerResource: Drupe::Gateway::\"gw\", \
         requestId: \"r0\")";
    let approve = |at: &str| {
        Event::builder("Drupe::Action::Approve", "request")
            .timestamp(5)
            .principal("Drupe::OAuthUser::\"alice\"")
            .resource("Drupe::Gateway::\"gw\"")
            .field("input", "at", Value::extension("datetime", at))
            .request_context("input", "at", Value::extension("datetime", at))
            .build()
    };
    for (at, expected) in [
        ("2024-01-01T00:00:00Z", Decision::Allow),
        ("2024-01-01T00:00:00.000Z", Decision::Deny),
    ] {
        let mut a = Authorizer::new(lowered());
        for event in &dogwood_language::parse_trace(submit).expect("trace parses") {
            a.is_authorized(event);
        }
        let response = decide(&mut a, &approve(at));
        assert_eq!(
            (response.decision(), errors(&response)),
            (expected, vec![]),
            "Approve at {at}"
        );
    }
}

/// Temporal matching of each extension type: a value written in a trace
/// (`f("…")`), written as a plain string, or built in code
/// (`Value::extension`), against a temporal literal and in a correlation with
/// the decided event's `context.input.v`.
///
/// A temporal literal of type `datetime`,
/// `duration`, or `ipaddr` is not accepted: the temporal grammar has a literal
/// form for `decimal` only, and reads `datetime("…")` as a macro call, so for
/// those types only correlations and string literals read the value. A
/// decimal compares as a number, so `1.5` equals `1.50`; the other types
/// compare by their text, so differently spelled equal values (`…00.000Z`,
/// `60m`, `10.0.0.1/32`) do not correlate.
#[test]
fn temporal_matching_of_each_extension_type() {
    const POLICY_LITERAL: &str = "permit (principal, action == T::Action::\"Dst\", resource);\n\
        forbid (principal, action == T::Action::\"Dst\", resource) when temporal { \
        formerly within 1h T::Action::\"Src\"::request{ input.v: LITERAL } };";
    const POLICY_CORRELATION: &str = "permit (principal, action == T::Action::\"Dst\", resource) \
        when temporal { formerly within 1h T::Action::\"Src\"::request{ input.v: context.input.v } };";
    enum Src {
        Trace(&'static str),
        Plain(&'static str),
        Code(&'static str),
    }
    let lowered = |ty: &str, policy: &str| {
        let schema = PolicySchema::from_cedarschema_str(&format!(
            "namespace T {{ entity U; entity R; \
             action \"Src\" appliesTo {{ principal: [U], resource: [R], context: {{ input: {{ v: {ty} }} }} }}; \
             action \"Dst\" appliesTo {{ principal: [U], resource: [R], context: {{ input: {{ v: {ty} }} }} }}; }}"
        ))
        .expect("action schema builds");
        LoweredPolicySet::from_str(policy, &ServiceSchema::defaults(), &schema)
    };
    let traced = |ts: i64, action: &str, v: &str| {
        let line = format!(
            "@{ts} scope(principal: T::U::\"u\", resource: T::R::\"r\") \
             request_context(input: {{ v: {v} }}) \
             T::Action::\"{action}\"::request(input: {{ v: {v} }}, callerPrincipal: T::U::\"u\", \
             callerResource: T::R::\"r\", requestId: \"r{ts}\")"
        );
        dogwood_language::parse_trace(&line)
            .expect("trace parses")
            .remove(0)
    };
    let built = |ts: i64, action: &str, v: Value| {
        Event::builder(&format!("T::Action::{action}"), "request")
            .timestamp(ts)
            .principal("T::U::\"u\"")
            .resource("T::R::\"r\"")
            .field("input", "v", v.clone())
            .request_context("input", "v", v)
            .build()
    };
    // The Dst decision after one Src event.
    let decide_after = |lowered: LoweredPolicySet, src: Event, dst: Event| {
        let mut a = Authorizer::new(lowered);
        a.is_authorized(&src);
        let response = decide(&mut a, &dst);
        (response.decision(), errors(&response))
    };
    // (Cedar type, constructor, a value, the same value spelled differently)
    let types = [
        ("decimal", "decimal", "1.50", "1.5"),
        (
            "datetime",
            "datetime",
            "2024-01-01T00:00:00Z",
            "2024-01-01T00:00:00.000Z",
        ),
        ("duration", "duration", "1h", "60m"),
        ("ipaddr", "ip", "10.0.0.1", "10.0.0.1/32"),
    ];
    for (ty, f, a, b) in types {
        let text = |arg: &str| format!("{f}(\"{arg}\")");
        let code = |arg: &str| Value::extension(f, arg);
        let is_decimal = ty == "decimal";

        // L: a temporal literal `f("a")`, a forbid: Deny when it matched.
        let literal = POLICY_LITERAL.replace("LITERAL", &text(a));
        if !is_decimal {
            assert!(
                lowered(ty, &literal).is_err(),
                "{ty}: a temporal literal of this type is not accepted"
            );
        } else {
            for (row, src, expected) in [
                ("L1", Src::Trace(a), Decision::Deny),
                ("L2", Src::Trace(b), Decision::Deny),
                ("L3", Src::Code(a), Decision::Deny),
            ] {
                let src = match src {
                    Src::Trace(arg) => traced(0, "Src", &text(arg)),
                    Src::Plain(arg) => traced(0, "Src", &format!("\"{arg}\"")),
                    Src::Code(arg) => built(0, "Src", code(arg)),
                };
                let dst = traced(5, "Dst", &text(a));
                assert_eq!(
                    decide_after(lowered(ty, &literal).expect("policy lowers"), src, dst),
                    (expected, vec![]),
                    "{ty} {row}"
                );
            }
        }

        // S: a string literal. An extension value does not match it, nor does
        // the trace text `f("a")` match the string `"f(\"a\")"`. A plain
        // string in the trace does not conform to the declared type, so that
        // event is dropped and matches nothing.
        for (row, literal, src, expected) in [
            ("S1", format!("\"{a}\""), Src::Trace(a), Decision::Allow),
            ("S2", format!("\"{a}\""), Src::Plain(a), Decision::Allow),
            ("S3", format!("\"{a}\""), Src::Code(a), Decision::Allow),
            (
                "S4",
                format!("\"{f}(\\\"{a}\\\")\""),
                Src::Trace(a),
                Decision::Allow,
            ),
        ] {
            let policy = POLICY_LITERAL.replace("LITERAL", &literal);
            let src = match src {
                Src::Trace(arg) => traced(0, "Src", &text(arg)),
                Src::Plain(arg) => traced(0, "Src", &format!("\"{arg}\"")),
                Src::Code(arg) => built(0, "Src", code(arg)),
            };
            let dst = traced(5, "Dst", &text(a));
            assert_eq!(
                decide_after(lowered(ty, &policy).expect("policy lowers"), src, dst),
                (expected, vec![]),
                "{ty} {row}"
            );
        }

        // C: a correlation `input.v: context.input.v`, a permit: Allow when it held.
        // (row, Src written or built with `a`, Dst written or built with this value,
        // Dst built in code, expected)
        let spelled = if is_decimal {
            Decision::Allow
        } else {
            Decision::Deny
        };
        for (row, src, dst_arg, dst_in_code, expected) in [
            ("C1", Src::Trace(a), a, true, Decision::Allow),
            ("C2", Src::Trace(a), a, false, Decision::Allow),
            ("C3", Src::Code(a), a, true, Decision::Allow),
            ("C4", Src::Trace(a), b, true, spelled),
            ("C5", Src::Trace(a), b, false, spelled),
        ] {
            let src = match src {
                Src::Trace(arg) => traced(0, "Src", &text(arg)),
                Src::Plain(arg) => traced(0, "Src", &format!("\"{arg}\"")),
                Src::Code(arg) => built(0, "Src", code(arg)),
            };
            let dst = if dst_in_code {
                built(5, "Dst", code(dst_arg))
            } else {
                traced(5, "Dst", &text(dst_arg))
            };
            assert_eq!(
                decide_after(
                    lowered(ty, POLICY_CORRELATION).expect("policy lowers"),
                    src,
                    dst
                ),
                (expected, vec![]),
                "{ty} {row}"
            );
        }
    }
}
