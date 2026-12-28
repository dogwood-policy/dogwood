# Dogwood

Dogwood is a governance language designed for AI agents and their tools. It
supports [Cedar](https://www.cedarpolicy.com/) policies and adds
[temporal conditions](dogwood-docs/guide/04-temporal-expressions.md)
(`formerly`, `previous`, `since`, and the `count` and `sum` aggregations) to
look back over an agent's recent events.

```text
permit(principal, action == Action::"Pay", resource)
when { context.input.amount < 1000 }
when temporal {
    formerly within 1h Action::"Approve"::response{ input.approver: context.input.approver }
};
```

This policy permits a `Pay` request below 1000 only if an `Approve` request
with the same principal and approver completed in the last hour.

This repository contains a **reference interpreter** for Dogwood. Its purpose
is to show the semantics of the language, with simple examples of the policies
that Dogwood supports. The reference interpreter is **NOT** intended for
production use. See [Security
considerations](#security-considerations-when-using-the-reference-interpreter)
for its important limitations.

📖 **[Read the full documentation →](https://dogwood-policy.github.io/dogwood/index.html)**

## Key features

- **Cedar-derived syntax** — familiar `permit`/`forbid` with `when`/`unless`
- **Temporal conditions** — express "since login," "formerly approved," rate
  limits, and windowed aggregations over an event history
- **Information providers** — computed facts, from a script in Rhai (an
  embedded scripting language for Rust) or from your own code, that Dogwood
  supplies at authorization time. A policy calls a provider like a function,
  for example `Strings::DigitCount(context.input.document).count`.
- **Compile-to-Cedar** — policies lower to standard Cedar. Each temporal
  condition and each provider call becomes an attribute in `context` that
  Dogwood sets at authorization time.
- **Pluggable backends** — the `PolicyEngine` and `TemporalEngine` traits let
  you replace the built-in backends (local Cedar evaluation and an in-memory
  event history) independently, for example with a remote policy store or a
  database
- **Language server** — the pure editor-agnostic `dogwood-lsp` workspace crate
  provides diagnostics and semantic tokens for `.dw` policies and `.dwschema`
  [event schemas](dogwood-docs/guide/03-event-schema.md). This repository
  includes no editor extension code. `dogwood-language` owns the canonical
  parser-backed syntax spans.

## Repository layout

| Path | Description |
|------|-------------|
| [`dogwood-syntax/`](dogwood-syntax/README.md) | Shared policy grammar and lossless concrete syntax |
| [`dogwood-language/`](dogwood-language/README.md) | The core Rust library — parser, interpreter, lowering, and API |
| [`dogwood-formatter/`](dogwood-formatter/README.md) | Source-preserving pretty-printer for Dogwood policies |
| [`dogwood-ops/`](dogwood-ops/README.md) | Operations that the `dogwood` CLI and the WebAssembly and Python bindings use, with serializable reports, and the `LiveAuthorizer`, which authorizes events one at a time |
| [`dogwood-docs/guide/`](dogwood-docs/guide/README.md) | The language guide (syntax, schemas, temporal expressions, providers, formal spec) |
| [`dogwood-cli/`](dogwood-cli/README.md) | The `dogwood` CLI (`format`, `check-parse`, `validate`, `lower`, `replay`, `explain`, `schema`), documented in the [CLI guide](dogwood-docs/guide/12-cli.md) |
| [`dogwood-lsp/`](dogwood-lsp/README.md) | The `dogwood-lsp` language server (diagnostics and semantic tokens over standard input and output, no editor extension) |
| [`dogwood-docs/examples/`](dogwood-docs/examples/) | Example policies with their schemas. Most also have a trace and the expected replay output |
| [`dogwood-language/configuration/`](dogwood-language/configuration/README.md) | Starter action schemas and event schemas |
| [`dogwood-lean/`](dogwood-lean/README.md) | A formal specification of the language in Lean 4, checked against the crate. It also holds a Lean port of the frontend, which the off-by-default `lean-frontend` feature of `dogwood-language` builds and links |

## Quick start

```bash
# Pretty-print a policy:
dogwood format policy.dw

# Validate a policy against its schemas:
dogwood validate policy.dw --policy-schema schema.cedarschema

# Lower to Cedar and see the output:
dogwood lower policy.dw --policy-schema schema.cedarschema --emit both

# Replay a trace and see verdicts:
dogwood replay policy.dw --policy-schema schema.cedarschema --trace events.log
```

### Worked example

The [`read_after_login`](dogwood-docs/examples/read_after_login/) example
permits a Read only if the same user successfully logged in within the last
hour:

```text
// policy.dw
@id("read_after_login")
permit (
    principal,
    action == Drupe::Action::"Read",
    resource
)
when temporal {
    formerly within 1h Drupe::Action::"Login"::response{ input.user: context.input.user }
};
```

Replay it against a trace of four events (a login request at t=0, its response
at t=5s, a read at t=10s and a read at t=2h):

```bash
$ dogwood replay dogwood-docs/examples/read_after_login/policy.dw \
    --policy-schema dogwood-docs/examples/read_after_login/schema.cedarschema \
    --trace dogwood-docs/examples/read_after_login/trace.log

@0 (time point 0): DENY
@10 (time point 1): ALLOW  [rules: 0]
@7200 (time point 2): DENY
```

Under the default event schema, `request` events are decision events, which
get a verdict. `response` and `error` events are history events, which Dogwood
records without a verdict. The number after `time point` counts only the
decision events, from 0.

The [authorizer](dogwood-docs/guide/00-introduction.md#5-the-authorizer)
denies the login request at t=0, because no policy permits `Login`. The login
response at t=5s records that the login succeeded. The authorizer allows the
read at t=10s, because the login response is 5 seconds old. `[rules: 0]` gives
the index of the policy that allowed the read, counted from 0 in `policy.dw`.
The authorizer denies the read at t=2h, because the login response is more
than an hour old.

You can also validate and lower to Cedar:

```bash
$ dogwood validate dogwood-docs/examples/read_after_login/policy.dw \
    --policy-schema dogwood-docs/examples/read_after_login/schema.cedarschema
OK: validation passed with no errors or warnings.

$ dogwood lower dogwood-docs/examples/read_after_login/policy.dw \
    --policy-schema dogwood-docs/examples/read_after_login/schema.cedarschema \
    --emit cedar-policies
@id("read_after_login")
note: this Cedar is NOT self-contained — temporal/provider fields were hoisted (1 temporal, 0 provider) and need Dogwood at authorize time.
permit(principal, action == Drupe::Action::"Read", resource) when { context.policy_0__temporal_0 };
```

The lowered Cedar replaces the temporal condition with the boolean attribute
`context.policy_0__temporal_0`, which Dogwood sets at authorization time from
the event history.

See the [Getting Started guide](dogwood-docs/guide/01-getting-started.md) for
a first policy, from the schema to the Rust code that decides a request, and
[`dogwood-docs/examples/`](dogwood-docs/examples/) for more examples.

## Using Dogwood as a Rust library

Add the crate to your `Cargo.toml`:

```toml
[dependencies]
dogwood-language = { git = "https://github.com/dogwood-policy/dogwood.git" }
```

See the [library README](dogwood-language/README.md) for the API overview and
the [API and Workflow guide](dogwood-docs/guide/07-api-and-workflow.md) for
detailed usage.

## AI agent integration

This repo ships agent skills that let AI coding assistants author Dogwood
policies from natural-language requirements. See
[AGENTS-README.md](AGENTS-README.md) for setup across Claude Code, Codex CLI,
Cursor, Copilot, and others.

## Security considerations when using the reference interpreter

The reference interpreter is **NOT** intended for use as an authorization
engine that enforces Dogwood policies. Its purpose is to let you test and
evaluate the semantics of Dogwood policies.

A production authorization engine must address several concerns that the
reference interpreter does not address, including these:

- **Event timestamp integrity.** The `Authorizer` of `dogwood-language` keeps
  the timestamps that it receives and does not check them. Timestamps must
  strictly increase in the order that Dogwood observes the events, and test
  authors must supply such timestamps. The `Authorizer` also accepts a trace
  that breaks this rule. Production systems should make sure that timestamps
  strictly increase and come from a trusted time source.

- **Event authentication.** The reference interpreter does not authenticate
  events. A production implementation should bind the authenticated caller
  identity as the principal before submitting events to an engine.

- **Event field consistency.** An event carries a logged record
  (`EventBuilder::field()`), which temporal conditions match, and a request
  context (`EventBuilder::request_context()`), which every `context.*`
  reference reads. If a policy reads a field and a temporal condition matches
  it, supply the same value to the logged record and the request context. The
  authorizer does not compare the two values, except for a field that the event
  schema pins to a context attribute (see
  [the mirror rule](dogwood-docs/guide/03-event-schema.md#the-mirror-rule-an-event-carries-the-key-it-reports-on)).
  If the logged record lacks the field, a temporal `forbid` with a
  [field pattern](dogwood-docs/guide/04-temporal-expressions.md#field-patterns)
  on that field cannot match the event. If the
  [action schema](dogwood-docs/guide/00-introduction.md#3-schemas) requires the
  field, the authorizer also rejects the event and does not add it to the
  history. If the request context lacks an attribute that the action schema
  requires, the authorizer denies the request.

- **Action naming consistency.** Events must use the same qualified action
  name as the policies (for example, `"{ServiceName}::Action::Transfer"`, not
  only `"Transfer"`). The authorizer rejects an event whose action the action
  schema does not declare, or whose kind the event schema does not declare. A
  rejected history event never enters the history, so temporal conditions
  cannot match it. As a result, the authorizer can allow a request that a
  temporal `forbid` would otherwise deny. The `Authorizer` of
  `dogwood-language` denies a decision event with an undeclared action.

- **Trace management.** The built-in `InMemoryTemporalEngine` keeps every
  event and has no eviction or size cap. Production deployments with sustained
  event volume should bound the size of the event store. The reference
  interpreter keeps its history only in memory, so a crash or restart loses
  it. A production deployment should store the history durably. The history
  holds each event in full, and events can contain sensitive data. A production
  deployment should protect this data and delete it when the data is not
  necessary.

- **The `net` feature.** With the off-by-default `net` Cargo feature of
  `dogwood-language`, provider scripts can make outbound HTTP requests with
  `http_get`. This function performs NO host or IP validation — it will connect
  to any address the URL specifies, including internal/private endpoints
  (169.254.169.254, 127.0.0.1, RFC-1918). Never construct the URL authority
  from untrusted event fields.
  [The `net` feature and `http_get`](dogwood-docs/guide/10-provider-schema.md#the-net-feature-and-http_get)
  in the provider schema guide shows the safe pattern.

- **Policy validation.** Always run `Validator::validate()` on lowered policies
  before authorizing. Neither lowering nor the authorizer runs it. Without it,
  policies with zero-length windows, references to undeclared events, or type
  mismatches can behave unexpectedly at runtime.

- **Audit logging.** Dogwood returns decisions but does not log them. A
  production implementation should log the decisions that `is_authorized()`
  returns, for compliance and forensics.

- **Multi-tenancy.** The default event schema pins the `callerPrincipal` field
  of every event kind to the request's principal. Under this pin, each temporal
  condition reads only the events of the requesting principal (see
  [universal symmetric pins](dogwood-docs/guide/03-event-schema.md#universal-symmetric-pins-key-local-semantics-and-the-partition-guarantee)).
  By default, the authorizer keeps one event history for all principals, and
  Dogwood applies the pin as a rewrite of each temporal condition.
  `AuthorizerBuilder::partition_temporal` keeps a separate history for each
  value of the pinned field instead. If an event kind does not pin the
  principal, events of other principals can change the result of a temporal
  condition. A production deployment must implement the isolation that it
  needs, for example with separate authorizer instances and event stores.

- **Rhai script sandboxing.** Provider scripts run in a Rhai engine with fixed
  limits for each evaluation (1,000,000 operations, a call depth of 64,
  strings of at most 64 KiB, and arrays and maps of at most 4,096 entries). A
  script that exceeds a limit stops with an error, and the decision fails
  closed (Deny). The limits are not configurable, and the engine has no
  wall-clock timeout. A provider that your own Rust code computes (a
  `ProviderResolver`) has none of these limits. If a deployment needs a time
  limit on decisions, it must enforce one outside the authorizer.

- **Error message information leakage.** Error messages from parsing,
  lowering, and validation include policy source, field names, and type
  details. If one policy set holds the policies of several tenants, an error
  returned to one tenant can show the structure of another tenant's policies.
  Production systems should sanitize or restrict error output.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md).

## Security

See [SECURITY.md](SECURITY.md).

## License

This project is licensed under the Apache-2.0 License. See [LICENSE](LICENSE).
