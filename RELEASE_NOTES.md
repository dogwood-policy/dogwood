# Dogwood Language — Release Notes

Release notes for the Dogwood policy language reference interpreter.

## [1.3.0] (2026-12-28)

### Summary

This release introduces ordered comparison between two `decimal`s in temporal
conditions. It adds `LoweredPolicySet::temporal_leaf_descriptors`, which
returns every temporal leaf of a policy set for an evaluator that receives all
the leaves on every request. 1.3.0 also includes performance improvements. On
large MCP-generated schemas, `dogwood validate` and `dogwood lower` run up to
23 times faster. With the Lean frontend, lowering and validation of 2,048
policies run 67 times faster (see
[faster lowering and validation](#faster-lowering-and-validation)).

This release requires Cedar 4.16.0. A build of the `lean-frontend` feature
requires Lean 4.36.0, or a prebuilt archive built for 1.3.0. A rule's revision
(the hash of its canonical lowered text) is the same in the two frontends and
under every Rust compiler. If 1.2.1 used the Lean frontend or a Rust release
earlier than 1.100, rules that contain some characters get new revisions (see
Breaking changes). All comparisons in this section are with 1.2.1.

### Highlights

#### Decimal ordering

A temporal condition can compare two `decimal`s with `<`, `<=`, `>` and `>=`.
The two compare by value, as Cedar's `lessThan` compares them, so
`decimal("9.5") < decimal("10.25")` is true. This rule forbids a refund of
more than the total of its order, when the same agent placed that order in the
last 24 hours.

```text
@id("refund_at_most_order_total")
forbid (principal, action == Shop::Action::"Refund", resource)
when temporal {
    exists (total: decimal). (
        formerly within 24h Shop::Action::"Order"::request{
            input.orderId: context.input.orderId, input.total: total
        }
        && context.input.amount > total
    )
};
```

Like Cedar, validation rejects an ordering of a `Long` against a `decimal`.
Write a constant that you compare with a decimal as a decimal literal, such
as `decimal("100.0")`, not `100`. In the Cedar part of a rule, order two
decimals with the decimal methods, such as `.lessThan(…)`. Cedar's `<` does
not accept decimals. See
[comparisons](dogwood-docs/guide/04-temporal-expressions.md#comparisons), and
the example bundles `refund_at_most_order_total` and
`refund_at_most_last_charge` in `dogwood-docs/examples`.

#### Faster lowering and validation

Against a schema with many actions, such as a schema that `dogwood schema mcp`
generates, lowering and validation take less time with the two frontends.
With the Lean frontend, they also take less time on large policy sets. The
`dogwood` CLI uses the Rust frontend.

| Operation | Input | 1.2.1 | 1.3.0 | Speedup |
|---|---|---|---|---|
| `dogwood validate` | 1 policy, 3,200 tools | 5.94 s | 0.26 s | 23 times |
| `dogwood lower` | 1 policy, 3,200 tools | 5.95 s | 0.27 s | 22 times |
| Rust frontend, library calls | 1 policy, 3,200 tools | 5.75 s | 0.23 s | 25 times |
| Lean frontend, library calls | 1 policy, 100 tools | 2.57 s | 37 ms | 69 times |
| Lean frontend, library calls | 1 policy, 3,200 tools | > 600 s | 1.18 s | > 500 times |
| Lean frontend, library calls | 2,048 policies, 2 tools | 57.6 s | 0.86 s | 67 times |
| Rust frontend, library calls | 2,048 policies, 2 tools | 288 ms | 282 ms | no change |

The speedup grows with the size of the schema. `dogwood validate` runs 3.8
times faster at 100 tools, 9.2 times at 800 tools and 23 times at 3,200
tools.

Each tool has two string inputs and a boolean output, and each policy has one
temporal condition. A library time is the time of the calls that parse, lower
and validate, without the process start-up and the file reads. Each time is
the median of 7 to 15 runs on an AWS EC2 c7i.8xlarge instance (Intel Xeon
Platinum 8488C, 32 vCPUs) with no other workload, one run at a time, with the
two releases on the same inputs. In each row, the slowest run of a release
took at most 1.09 times as long as its fastest. The "> 600 s" is one run that
did not finish within 600 s.
[Performance](#performance) lists the changes.

### Added

- **A temporal condition orders two `decimal`s with `<`, `<=`, `>` and `>=`,
  by value.** See [decimal ordering](#decimal-ordering).
- **`LoweredPolicySet::temporal_leaf_descriptors` returns a
  `TemporalLeafDescriptor` for every temporal leaf of a lowered set, in rule
  order and then leaf order.** It has no action argument, so an evaluator
  that receives all the leaves on every request gets the same descriptors for
  each request. Each descriptor has the action scope that its rule declares.
  A rule over an action list keeps the list, where `temporal_slice` narrows
  the scope to one action. The condition text of each descriptor is
  the text that `temporal_slice` gives for the leaf.
- **`Value::order` orders two integers, or two decimals by value.** It returns
  `None` for any other pair, and for a decimal that Cedar rejects.
- **The `corpus` feature has eleven new temporal cases, 1216 to 1226, that
  order two decimals.** An engine that compares two decimals as text, and not
  by value as Cedar's `lessThan` does, fails each of them.
- **In an action schema, a list of entity types, a list of an action's
  parents and a list of an enum's choices can end with a comma.** For
  example, `principal: [User, Group,]` and `enum ["red", "blue",]`. Cedar
  4.16 allows it, and 1.2.1 rejected such a schema.
- **An action schema can declare an `external` entity type with an enumerated
  entity type among its ancestors.** Cedar 4.16 allows it, and 1.2.1 rejected
  such a schema. Validation still rejects a rule against it, because the
  schema is incomplete.

### Breaking changes

- **Dogwood requires exactly Cedar 4.16.0 (`cedar-policy` and
  `cedar-policy-core`).** 1.2.1 required 4.14.0. The `mcp-schema` feature
  requires `cedar-policy-mcp-schema-generator = "=0.9.0"` and
  `mcp-tools-sdk = "=0.6.0"`, where 1.2.1 required `=0.7.0` and `=0.5.0`.
  Version 0.9.0 requires Cedar 4.16.0.
- **A build of the `lean-frontend` feature without a prebuilt archive requires
  Lean 4.36.0.** 1.2.1 required Lean 4.34.0. The build script does not use a
  prebuilt archive built with Lean 4.34.0, and the build fails if
  `DOGWOOD_LEAN_PREBUILT` names one. The formal specification in
  `dogwood-lean/` also requires Lean 4.36.0. The specification and the Lean
  frontend build against cedar-lean `v4.16.0` and Batteries `v4.36.0`, where
  1.2.1 used `v4.14.0` and `v4.34.0`. See
  [the Lean frontend](dogwood-language/README.md#the-lean-frontend-feature-lean-frontend).
- **In a policy set that you do not validate, an ordering of two decimals
  compares them by value.** In 1.2.1, such an ordering was false.
- **The two frontends write strings, ids, attribute names, patterns and
  provider arguments with the escapes of Rust 1.100.1, whatever Rust release
  builds the crate.** They do so in the text that a rule's revision hashes
  (see
  [stable policy identity](dogwood-docs/guide/07-api-and-workflow.md#stable-policy-identity-ids-revisions-versions-opt-in))
  and in Dogwood's own messages. The Cedar policies of `as_cedar()` and the
  schema of `cedar_schema_str()`, which `dogwood lower` prints, keep the
  escapes of the compiler.
- **Some rules get new revisions, and the policy sets that contain them get
  new version hashes (`LoweredPolicySet::version_hash`).** The 1.2.1 Rust
  frontend used the escapes of the compiler, and the 1.2.1 Lean frontend used
  those of Rust 1.98.1. A rule gets a new revision if it contains a character
  that 1.2.1 escaped differently from Rust 1.100.1. With Rust 1.99.1, the
  character is a grapheme extender (such as a combining accent) after another
  character, or a printable character that Unicode 18.0.0 adds. With Rust
  1.98.1, and in the Lean frontend, the character can also be U+FF9E or U+FF9F
  at the start of a string. The 1.2.1 Lean frontend also wrote some escaped
  characters in a provider output field's name differently.

### Fixed

- **A `def temporal` body that is only `tp(?t)`, or `(tp(?t))`, is the `tp`
  condition.** 1.2.1 read it as a call to a macro named `tp`, and rejected it
  as macro-in-macro.
- **A `def temporal` macro call accepts a `decimal("…")` literal as an
  argument.** 1.2.1 read the literal as a call to a macro named `decimal`, and
  rejected it as an unknown macro.

#### Performance

- **The Lean frontend lowers a policy set in time linear in its number of
  policies.** In 1.2.1, the Lean frontend took time quadratic in the number of
  policies to compute the version hash and to lower the rules. The merge of
  the policy sets that `lower_many` lowers together also took time quadratic
  in the number of policies.
- **With the Lean frontend, lowering and validation against a schema with
  many actions take less time.** 1.2.1's Lean frontend took time at least
  quadratic in the number of actions to read the schema, and to lower and
  validate against it. A schema that `dogwood schema mcp` generates has one
  action for each tool.
- **The Rust frontend lowers a policy set in less time against a schema whose
  action contexts refer to many common types.** `dogwood schema mcp`
  generates such a schema, with a common type for the input and the output of
  each tool. In 1.2.1, lowering took time quadratic in the number of tools of
  such a schema.
- **The specification's validity check, which
  `dogwood-lean/conformance/run.sh` runs, takes less time on long `&&` chains
  and on schemas with many actions.** It decides whether every quantified
  variable of a temporal condition is
  [range-restricted](dogwood-docs/guide/04-temporal-expressions.md#writing-temporal-expressions-that-are-accepted)
  in time O(n log n) in the size of the condition. In 1.2.1, this decision
  took time factorial in the length of a `&&` chain, and Cedar validation took
  time quadratic in the number of actions.
- **The specification's evaluator searches the history newest first in
  `formerly`, `previous` and `since`.** 1.2.1 searched from the oldest event.
  The search takes less time when the history is much longer than the window.
  It takes more time when the window covers most of the history and the only
  match is the oldest event in the window. `dogwood-lean/conformance/run.sh`
  replays each trace with this evaluator.

### Upgrade notes

- Allow Cedar 4.16.0 in your own Cedar requirements. If you use the
  `mcp-schema` feature, also allow `cedar-policy-mcp-schema-generator` 0.9.0
  and `mcp-tools-sdk` 0.6.0.
- Move every dependent in a dependency graph to 1.3 together. Cargo builds all
  of them against one 1.x release of `dogwood-language`.
- Replace a prebuilt Lean frontend archive built for 1.2.1 with one built for
  1.3.0. To build the `lean-frontend` feature without a prebuilt archive, or to
  build the formal specification, install Lean 4.36.0.
- In a custom `TemporalEngine`, or other code that evaluates temporal
  conditions itself, order decimals by value, as Cedar's `lessThan` does. To
  test the code, run it on the `corpus` cases 1216 to 1226.
- If 1.2.1 used the Lean frontend or a Rust release earlier than 1.100, expect
  new revisions for some rules. Breaking changes shows which characters cause
  them. Expect new version hashes for the policy sets that contain such
  rules. A new revision of such a rule does not mean that the rule changed.

## [1.2.1] (2026-12-03)

### Summary

This patch release reads a record `{__extn: {fn: "ipaddr", arg: "…"}}` as an
ordinary record, and trace text such as `datetime("2024-01-01", "x")` as a
string, not as Cedar extension values. It also adds a guide article on what
the formal semantics of Dogwood proves. All comparisons in this section are
with 1.2.0.

### Fixed

- **A record `{__extn: {fn: "ipaddr", arg: "…"}}`, which names the Cedar type
  `ipaddr` in place of its constructor `ip`, is an ordinary record.** 1.2.0
  read it as an IP address. Cedar's JSON has no `ipaddr` function.
- **In a trace, `datetime("…")`, `duration("…")`, `ip("…")` and
  `decimal("…")` are extension values only when the argument is exactly one
  string literal.** A call whose argument only starts and ends with a quote,
  such as `datetime("2024-01-01", "x")`, is a string with the same text. 1.2.0
  read it as an extension value with a malformed argument, which made the
  request nonconforming.

### Documentation

- **The guide has an article about the formal semantics of Dogwood 1.2.** See
  [what Dogwood 1.2's formal semantics proves about your
  policies](dogwood-docs/guide/articles/formal-semantics.md).

## [1.2.0] (2026-11-18)

### Summary

This release adds a formal specification of Dogwood in Lean, the `dogwood-ops`
crate, the `dogwood-lsp` language server and Verus proofs about the checks on
`exists` binders and aggregation `for` lists.

The authorizer and the validator also check each input against its
declaration. Policies and schemas that 1.1.2 accepted despite a mismatch can
fail validation or fail to load (see Fixed), and the authorizer can deny
requests and drop events that 1.1.2 accepted (see Breaking changes).

Some verdicts change, with no error, for input that both versions accept. The
release also requires Cedar 4.14.0, moves MCP schema generation behind the
`mcp-schema` Cargo feature, and adds the `max_horizon` event-schema directive
and Rust APIs to replace policies in a running authorizer and to see rejected
events. All comparisons in this section are with 1.1.2.

### Highlights

#### `dogwood-lean`: a formal specification in Lean

`dogwood-lean/` is a Lake project in the repository that states in Lean 4, on
cedar-lean `v4.14.0`, what each decision means and what validation requires.
It is for implementers who want to prove an engine correct. Its theorems rest
only on Lean's three standard axioms, and one proves that at a decision whose
checks pass, over conforming events, each rule of a valid policy set evaluates
to a Boolean or to a runtime error that validation cannot rule out.
`conformance/run.sh` compares the specification's verdicts and validation
findings (by category) with the crate's, on the guide's examples, crate test
corpora and probes of the specification's rules, and fails on a disagreement
that its baseline does not list. The off-by-default `lean-frontend` feature of
`dogwood-language` links a Lean port of the crate's frontend, which
`ServiceSchemaBuilder::frontend` selects in place of the Rust frontend, or
alongside it to compare the two. A build with the feature needs a prebuilt
archive, or Lean 4.34.0 and the repository's `dogwood-lean/`. See
[the specification README](dogwood-lean/README.md) and
[the Lean frontend](dogwood-language/README.md#the-lean-frontend-feature-lean-frontend).

#### `dogwood-ops`: the CLI's operations as a Rust library

`dogwood-ops` is a crate on crates.io with the operations of the `dogwood` CLI,
other than `format`, as functions. Each function returns a serializable report
or an `OpError`, which the CLI prints as its `--format json` output. Its
`LiveAuthorizer` authorizes one event per call and returns an error for an
unknown action or kind, an out-of-order timestamp or a dropped history event.
It is for Rust programs that run these operations in process instead of calling
the CLI. See [the `dogwood-ops` README](dogwood-ops/README.md).

#### `dogwood-lsp`: a language server

`dogwood-lsp` is an editor-agnostic language server for `.dw` policies and
`.dwschema` event schemas. For each open policy, it publishes the diagnostics
that `dogwood validate` gives with the policy's schemas, providers and macros.
It finds them in the policy's directory or a parent directory in the
workspace, or reads their paths from its initialization options. It also
publishes diagnostics for each open event schema, and semantic tokens that an
editor can show as syntax highlighting. It is for policy authors whose editor
has a Language Server Protocol client, and it ships no editor extension. It is
in the repository, not on crates.io. To build and configure it, see
[the `dogwood-lsp` README](dogwood-lsp/README.md).

#### Verus proofs about the `exists` and `for` checks

Dogwood checks the `exists` binders and aggregation `for` lists of a temporal
condition when it parses a temporal block, and again after macro expansion.
Verus proofs in `dogwood-language` show that these checks cannot panic on a
binder that is still a macro parameter (`?p`) or fresh binder (`$t`), index out
of bounds or cause an arithmetic overflow, and that they end if the helper
functions they call end. The proofs assume that these helper functions do not
panic or run forever, and do not cover the parser, macro expansion, stack
overflow or whether the checks accept the right conditions. To check the proofs,
run `cargo verus verify` from the root of the repository, with Verus release
`0.2026.09.20.aef82ed`, which matches the `vstd` version that `dogwood-language`
requires.

### Added

- **The event-schema directive `max_horizon = <interval>` makes
  `dogwood validate` (not `lower` or `replay`) reject a condition whose nested
  `within` windows along one chain add up to more than the interval.** See
  [capping the look-back](dogwood-docs/guide/03-event-schema.md#capping-the-look-back-max_window-and-max_horizon).
- **`Authorizer::update_policies` replaces an authorizer's policies and keeps
  its temporal history.**
- **`Authorizer::submit` returns `Rejection::Nonconforming` for a dropped
  history event.**
- **`AuthorizerBuilder::mirror_rule` selects `MirrorRule::Strict` (the
  default), `Current` or `Unchecked`, which skips only the checks on mirrored
  and pinned fields.** No setting makes the authorizer ingest every event as
  1.1.2 did.
- **`ParsedPolicySet::with_ids` gives opt-in stable policy ids, and
  `PolicyRef`, `LoweredPolicySet::version_hash` and
  `TemporalField::content_hash` identify a rule, a policy set and a temporal
  leaf.** See
  [stable policy identity](dogwood-docs/guide/07-api-and-workflow.md#stable-policy-identity-ids-revisions-versions-opt-in).
- **`PolicyEngine` and `TemporalEngine` have new trait methods with defaults,
  among them `PolicyEngine::authorize`, `TemporalEngine::set_authored_leaves`
  and `TemporalEngine::try_observe`.**
- **An action schema can declare `external` entity types and actions
  (Cedar 4.14), but `dogwood validate` then fails each rule, and the
  authorizer denies every decision for an `external` action.**
- **The Rust API has these other new items.** `Diagnostics::erroring`,
  `LoweredPolicySet::check_event_conformance`, `LoweredPolicySet::check_event`,
  `EventSignature::check_pins`, `EventPin::is_symmetric`, `decision_request`,
  `DecisionRequestCache`, `Value::extension`, `Value::is_null`,
  `Value::canonical`, `Event::canonical`, `Value::canonical_decimal`,
  `ParsedPolicy::effect`, `ParsedPolicy::temporal_construct_counts`,
  `LoweredPolicySet::policy_schema`, `PolicySchema::cedarschema_str`,
  `LoweredPolicySet::temporal_slice`, `temporal_ast::condition_text`,
  `temporal_ast::parse_condition`, `temporal_ast::field_path::{join, split}`,
  `syntax::policy_spans`, `syntax::event_schema_spans`, `spec_entities` and
  `EventSignature::spec_fields`.

### Breaking changes

#### Requests, events and provider outputs must match their declarations

- **The authorizer denies a request that does not match the action schema
  (`nonconforming request`).** Such a request has a context that does not
  match the action's declared context, or a principal or resource type
  outside `appliesTo`. Under the default event schema, a principal or
  resource of the wrong type gives `nonconforming decision event` instead.
  Under the Drupe template, the base action schema of `dogwood schema mcp`,
  every request must supply `system.now` as a `datetime`. The authorizer also
  denies every request with a top-level context attribute whose name is
  `providers` or ends in `__temporal_` and one or more digits
  (`x__temporal_0`), even when the set has no temporal or provider leaf and
  `dogwood validate` passes.
- **The authorizer denies a decision event whose logged fields do not match
  its event signature (`nonconforming decision event`).** It does not record
  such an event. Causes include a missing required field, a wrong type, an
  entity without its namespace, a value outside its enum, an unlogged pinned
  field and an undeclared action.
- **The authorizer drops a history event (by default a `response` or `error`
  event) that does not match its event signature.** It also drops one whose
  action and kind the event schema does not declare. No later temporal
  condition sees a dropped event, so verdicts that depended on it can change,
  in either direction. `Authorizer::is_authorized` returns `None` for a
  dropped event, as for a recorded one.
- **A logged field that mirrors the request must hold the value in the
  event's scope or request context.** The fields that mirror the request are
  `callerPrincipal`, `callerResource` and every field pinned to `principal`,
  `resource` or a context path. When the event has no such value, the field
  must be absent. The authorizer drops a history event and denies a decision
  event that breaks this rule. Under the default event schema, it drops every
  history event with no principal in its scope. See
  [the mirror rule](dogwood-docs/guide/03-event-schema.md#the-mirror-rule-an-event-carries-the-key-it-reports-on).
- **The authorizer denies a decision when a provider output is not a value of
  its declared type (`nonconforming provider output`).** Every provider call
  in the set runs on every decision event, so a script that returns a bad
  output (for example, for an absent argument) also denies decisions for
  actions whose rules never call it.

#### Verdicts change for input that both versions accept

- **A `null` in a logged field, the request context or a provider output
  counts as absent.** As a result, `*` and binders do not match it and `has`
  is false for it. Arrays compare as sets in temporal correlations.
- **`dogwood replay`, `parse_trace` and `replay_log` read `datetime("…")`,
  `duration("…")`, `ip("…")` and `decimal("…")` in a trace as Cedar
  values.** 1.1.2 read them as strings, so Cedar conditions on them can decide
  differently.
- **In temporal conditions, pins and provider arguments, `principal.id`,
  `principal.type`, `resource.id` and `resource.type` are ordinary
  attributes.** When the request supplies no entity data, the value is
  absent, so a predicate that correlates on it matches no event. 1.1.2 fell
  back to the uid's id or type name.
- **A `principal` or `resource` provider argument reads the request scope, not
  the logged `callerPrincipal` or `callerResource`.** Results differ only
  under an event schema that does not declare that field.
- **A pin to `principal`, `resource` or a context path on every event kind
  gives
  [key-local semantics](dogwood-docs/guide/03-event-schema.md#universal-symmetric-pins-key-local-semantics-and-the-partition-guarantee)
  whatever the field is called, as the default `callerPrincipal` pin does.**
  This can change `previous` and `since` verdicts.
- **The authorizer ignores entity data that a request supplies for a declared
  action, and uses the schema's action entities.** 1.1.2 denied such a
  request unless the data matched the schema.
- **In temporal conditions and pins, an attribute whose name holds a dot
  (`"user.id"`) and the attribute `id` inside `user` are different fields.**
  In 1.1.2, when the request context held both, `context.input.user.id` could
  read the value of `"user.id"`.
- **A bare type name in an action's context also resolves in the root
  namespace, as in Cedar.** A spliced `...inputs(A)` or `...outputs(A)` of a
  root-namespace common type then has its fields, which events must log as
  their signature requires.

#### Build, dependencies and Rust API

- **MCP schema generation exists only with the off-by-default `mcp-schema`
  Cargo feature.** This applies to `dogwood schema mcp`,
  `mcp_to_cedar_schema[_with_template]`, `DRUPE_TEMPLATE` and
  `PolicySchema::from_mcp_manifest[_with_template]`. A default `dogwood`
  build reports `unrecognized subcommand 'mcp'`.
- **Dogwood requires exactly Cedar 4.14.0.** Lowered Cedar text has fewer
  parentheses and keeps `has a.b.c` as one test, so stored or hashed lowered
  policies can change.
- **`dogwood-language` requires `vstd = "=0.0.0-2026-09-20-0158"` and
  `rustc-literal-escaper = "=0.0.8"`.** The `mcp-schema` feature requires
  `cedar-policy-mcp-schema-generator = "=0.7.0"` and `mcp-tools-sdk = "=0.5.0"`.
  A dependent's own requirements must allow these versions. The crate
  declares `links = "dogwood_lean"`, so a dependency graph can hold only one
  copy of `dogwood-language` 1.2 or later.
- **The authorizer denies a decision when a temporal engine binds a name that
  is not a leaf, or leaves unbound a leaf that a policy reads.**
- **A distincter must be a Cedar identifier with nothing around it.** Any
  other string gives `Error::InvalidDistincter`.

#### CLI output

- **`dogwood replay` prints `REJECTED, not ingested` for a dropped history
  event.** Its JSON report adds a `rejected` array when it drops one. It still
  exits 0, so CI must check the output for `error:` and `REJECTED` lines.
- **`dogwood explain` quotes an attribute name that is not a Cedar identifier,
  and puts parentheses around an `if` operand of `&&` or `||`.** In
  `--format json`, a span in a `def cedar` body is a byte offset in the file
  that defines the macro, where 1.1.2 counted from the start of the body.
- **Validation, temporal and provider messages name entity types with their
  namespace (`Drupe::Tool2_Input_mode`).**

### Changed

- **A temporal `principal.<path>` or `resource.<path>` whose type differs
  between two entity types the rule admits validates where each use is well
  typed, as in Cedar.** 1.1.2 rejected every such read when one action of
  the rule admits both entity types.

### Deprecated

- **`Diagnostics::determining` and `PolicyRef` replace `Diagnostics::reason`
  and `DogwoodRuleRef`.** The old items stay supported in 1.x.

### Fixed

#### Validation checks

`dogwood validate` and `Validator::validate` reject these policy sets and
schemas, which 1.1.2 accepted. `dogwood lower`, `dogwood replay` and the
authorizer still load them.

- **A rule that Cedar finds false for every request its scope admits fails.**
- **A temporal condition that reads an optional attribute needs a `has` test
  that guards it in the Cedar part of the rule.**
- **Validation type-checks temporal conditions, their event-schema fields,
  pins and provider arguments for every action, principal type and resource
  type the rule admits.** Entity types compare by qualified name, and action
  literals must name declared actions. A variable that an event-schema field
  binds must have a type that covers every value of the field. A provider
  argument must have exactly its declared type, so a bare `principal`, the
  whole `context` and every `datetime`, `duration` or `ipaddr` value fail. A
  rule fails on a read of `principal.id`, `principal.type`, `resource.id` or
  `resource.type` when an entity type it admits does not declare that
  attribute. A pin, the default `callerPrincipal` pin included, must read
  `principal`, `resource` or a declared, required attribute of a type the
  pinned field can hold.
- **A binder's type must be `Long`, `String`, `Bool`, `decimal`, `Timepoint` or
  a declared entity type with its namespace, and applies only in its own
  body.**
- **A provider method's `inputType` must match the output type of the stage
  before it.**
- **Temporal conditions reject terms of type `datetime`, `duration` and
  `ipaddr`, and `decimal("…")` literals that Cedar rejects.**
- **An event-schema field whose type names neither a builtin type nor a
  declared entity type takes no pin and no argument other than `*`.**
- **An aggregation `for` list must not repeat a name, and a wildcard must not
  be a comparison operand.**
- **An `==` or `!=` between a variable and a term that is not a variable
  fails when the two sides have different entity types.**
- **In a temporal condition, an `==` or `!=` between two sets or two records
  whose types differ only in entity types or in record attributes fails, as in
  Cedar.** A predicate argument fails in the same way when it is a set of
  records whose type differs from the field's.
- **When the set has temporal or provider leaves, the Cedar part of a rule
  must not read `context` whole.**
- **A rule must not read a top-level context attribute whose name is
  `providers` or ends in `__temporal_` and one or more digits.**
- **An enumerated entity type must not be an ancestor of another entity
  type.**

#### Load errors

These errors are new in 1.2.0, for input that 1.1.2 loaded.

- **In every command, an event kind declared twice is an error.** So is a
  `max_window` whose length in seconds overflows a signed 64-bit integer.
- **Lowering fails when any action's context declares an attribute with the
  name of one of the set's temporal leaves (`<rule>__temporal_<n>`).** This
  applies to `dogwood validate`, `lower` and `replay`, and to lowering in
  Rust. Lowering also fails when any action's context declares `providers`
  and the set calls a provider, unless the attribute is the provider type of
  an earlier lowering.

#### Other fixes

- **A common type that contains itself is an error, not a stack overflow.**
- **A provider output field whose name is not a Cedar identifier lowers.**
- **A provider output field of a builtin type keeps that type in a namespace
  that declares a type of the same name.**
- **A macro expansion error in a temporal block, or in a `def` body of the
  policy file, points at its position in that file.**
- **Validation diagnostics list entity types and request environments in name
  order, so they are the same on every run.**

### Documentation

- **The event-schema chapter describes the mirror rule and the `max_horizon`
  cap.**
- **The API and workflow chapter describes stable policy identity, retries and
  event ids, and the mirror-rule options.**
- **The formal-specification chapter describes the event-log contract and the
  check that runs before an event is observed.**

### Experimental

These are non-official, opt-in features. Their syntax and behavior may change
or be removed in a future release.

- **With `experimental-arithmetic`, an aggregate inside a compound operand
  gets the pins and validation checks of a bare aggregate.** An array constant
  in such an operand fails lowering.

### Upgrade notes

- Run `dogwood validate` on each policy set. Guard a temporal read of an
  optional attribute with an earlier `when { context.input has tag }` clause,
  or, if the condition holds when no event matches (`!formerly`,
  `count … <= N`), with
  `when { if context.input has tag then temporal { … } else true }`.
- Under the default `callerPrincipal` pin, remove a binder that only
  correlates on `callerPrincipal`, because the pin already does.
- Where a rule admits a principal type that a predicate's action does not,
  scope the rule with `principal is …`. Replace a temporal test of
  `principal.type` or `resource.type` with `principal is …` or
  `resource is …` in the scope. In both cases, if the condition holds when no
  event matches, add a copy of the rule without the temporal condition for
  the other types.
- To keep a rule that reads `principal.id`, write one copy of it for each
  entity type that declares `id` (`principal is A::User`), and supply `id` in
  each request's entity data. Under the Drupe template, declare `id` on
  `Drupe::User` first (in your own template, or in the generated schema). A
  rule that tests one fixed principal can instead compare `principal` in its
  scope.
- Compare `datetime`, `duration` and `ipaddr` values in Cedar conditions, not
  in temporal ones.
- Replay existing traces. Log each event with the scope it reports on, and
  write extension values with their constructor, or with `Value::extension`
  in Rust.
- `dogwood validate` does not run provider scripts, so check them with
  `dogwood replay`, also for requests where an argument is absent.
- Regenerate stored or hashed lowered policies.
- In a custom `PolicyEngine`, override `authorize` to report which policies
  erred.

## [1.1.2] (2026-11-11)

### Summary

This patch release limits the depth and the size of the trees that parsing,
macro expansion and lowering build, where earlier releases could overflow the
stack or run out of memory.

### Breaking changes

- **A rule with four or more `when` or `unless` clauses lowers to a balanced
  `&&` tree, so its lowered Cedar text and JSON change.** Evaluation order
  does not change.

### Added

- **`ParseOptions` sets the two limits (`max_depth` and `max_nodes`) for
  `ParsedPolicySet::parse_with`, `LoweredPolicySet::from_str_with` and
  `LoweredPolicySet::from_many_str_with`.** The other entry points use
  `DEFAULT_MAX_DEPTH` and `DEFAULT_MAX_NODES`.

### Fixed

- **Nesting or chaining deeper than 32 levels in policy or event-schema text
  is a parse error.** In policy text, `ParseOptions::max_depth` sets this
  limit. In a chain such as `a || b || …`, each term adds one level, and in a
  `has` path, each segment does.
- **A policy set whose macro expansion or lowering needs more than
  `ParseOptions::max_nodes` tree nodes (default 1,000,000) is an error.**
- **A temporal keyword must end at a word boundary.**
- **A Cedar action schema with more than 64 brackets, records or `Set<…>`
  types open at once is an error (`Error::ActionSchema`).**
- **The guard of a relativized pinned leaf (a pinned `previous`, or a positive
  `since`) is a balanced tree, not a chain.** Verdicts do not change.
- **A syntax error in a `def cedar` body of the policy file points at its
  position in the body.**

### Upgrade notes

- If a policy fails a limit, shorten its chains or nesting, or in Rust pass a
  larger `ParseOptions` to a `_with` entry point. The `dogwood` CLI has no
  option for the limits.
- Treat stored or hashed lowered policies of rules with four or more clauses,
  and stored relativized pinned leaves, as new.

## [1.1.1] (2026-10-29)

### Summary

This patch release makes the parser read policy text as Cedar does. 1.1.0
gave some text a meaning other than the written one, such as a temporal
threshold outside the `i64` range, which it read as `0`.

### Breaking changes

- **A `//` comment does not change a policy, also in a `temporal` block or a
  `def` body.** 1.1.0 read part of some comments as policy text, so such a
  policy can decide differently.

### Fixed

- **A block whose closing `}` follows a `//` comment on the same line is a
  syntax error, because the `}` is part of the comment.**
- **An integer literal outside the `i64` range is an error in the Cedar and
  temporal dialects.**
- **A `def temporal` body must not use a plain identifier as a variable or
  binder.**
- **A chain of relational operators without parentheses is an error.**
- **The right-hand side of `has` must be an attribute path, so a name that is
  not an identifier needs quotes.**
- **The right-hand side of `like` must be one string literal.**
- **A provider argument must not use `-` except directly before a number.**
- **A record key must be a string literal or an unqualified name, and must
  not repeat.**
- **A provider call names the same provider however its qualified name is
  spaced.**
- **`expanded_source` quotes a record key that Cedar reserves.**

### Upgrade notes

- Run `dogwood validate` on each policy set, and rewrite the text that it
  rejects. In a `def temporal` body, write `$x` for a variable that the macro
  binds itself, or declare a `?x` parameter.
- Render `expanded_source` again from the original source. Text that 1.1.0
  rendered can contain `has "x".y`, which 1.1.1 does not parse.

## [1.1.0] — 2026-10-09

### Summary

This release adds enum-typed provider values, two new policy tooling commands
(`dogwood format` and `dogwood explain`), and a `lower_many` API for lowering
several policy sets into one. It also hardens the provider pipeline so that
wrong-shaped or out-of-enum provider values fail closed. The provider-value
change carries one source-level breaking change for Rust API consumers; policy
authoring and existing `providers.json` files are unaffected.

### Breaking changes

- **providers**: `ProviderDeclarations` and `ParamType` gain public fields
  (`entity_type_decls`, `entity_type`) and now derive `Default`. Rust struct
  literals must add the new fields or end in `..Default::default()`, and
  exhaustive destructuring patterns need `..`. JSON input is unaffected —
  existing `providers.json` files load as before.

### Added

- **providers**: Enum-typed provider values. A providers file can declare
  entity-type enums (e.g. `GuardDuty::Severity` with `enum: ["LOW", "HIGH"]`)
  and type provider values by them, so Cedar catches typos in policies and an
  out-of-list value is denied at runtime. Only the enums actually used by the
  providers and methods a policy set calls are exported, each once, into the
  action schema's home namespace (with `::` rewritten to `_` and tagged
  `@dogwood_provider_enum`). Authoring is unchanged; Cedar diagnostics map back
  to the declared enum names.
- **syntax**: New `dogwood-syntax` crate (`dogwood-syntax`) owning the
  shared concrete syntax — the Pest policy grammar, a lossless tokenizer, and
  grammar-derived spans. Both the semantic parser and the formatter now parse
  through it, so the two grammars cannot drift.
- **formatter**: `dogwood format`, a source-preserving pretty-printer for `.dw`
  policy source. It formats from a lossless token stream, so comments, BOMs,
  strings, and authored operator spelling are preserved — only whitespace
  changes. Formatting is idempotent, targets an 80-column width, and returns
  unparseable source unchanged, making it safe for editor save hooks. New crate:
  `dogwood-formatter` (`dogwood-formatter`).
- **informalize**: `dogwood explain`, a deterministic policy-to-semi-English
  translator (`ParsedPolicySet::informalize` / `ParsedPolicy::informalize`),
  so a policy can be checked against the requirement it came from. It is a pure
  function of the AST plus optional action and event schemas — no language
  model — and is meaning-preserving. Text and JSON output
  (`--format json`) are supported.
- **api**: `lower_many(policies, policy_schema)` lowers several parsed policy
  sets, each under its own `Distincter`, into one `LoweredPolicySet` over a
  policy schema augmented once. `LoweredPolicySet::from_many_str` is the
  parse-then-lower one-call form. New public surface: `Distincter` (validated
  as a Cedar identifier at construction), `lower_many`, `from_many_str`, and
  `Error::{DuplicateDistincter, NoPolicies, MismatchedServiceSchema}`.

### Changed

- **api**: `ServiceSchema` is now `Arc`-backed; `clone` is a reference-count
  bump. The public surface is unchanged. Every entry passed to `lower_many`
  must be parsed with a clone of one `ServiceSchema`, checked by identity.
- **validation**: `ValidationWarning::Extension` now declares `Warning`
  severity, so `dogwood validate --format json` no longer labels dialect
  warnings `"severity": "error"`.

### Fixed

- **render**: A temporal gensym binder (`t$78`) no longer aliases a user binder
  spelled `t_78` in `expanded_source`; the gensym becomes `t_78_1`. Output is
  byte-identical when nothing collides.

### Documentation

- **events**: Clarified event semantics with a checked enforcement example —
  how events represent attempts and completions, how observed ingestion order
  differs from the timestamps used for time windows, and the caller's ordering
  and timestamp requirements.

### Experimental

These are non-official, opt-in features. Their syntax and behavior may change
or be removed in a future release, and they are off by default.

- **temporal**: Arithmetic in temporal comparison operands, gated behind the
  off-by-default `experimental-arithmetic` Cargo feature (forwarded by the
  `dogwood` CLI). A default build rejects compound operands with "arithmetic in
  comparison operands is not yet supported"; with the feature on, policies are
  accepted and validation warns once per policy set that the operators are
  experimental and may change.

### Upgrade notes

- Rust consumers constructing `ProviderDeclarations` or `ParamType` by struct
  literal must add the new fields or `..Default::default()`; exhaustive
  destructuring patterns need `..`. No changes are required for
  `providers.json` input or for policy authoring.



