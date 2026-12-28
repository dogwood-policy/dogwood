#![doc = include_str!("../README.md")]

// ─── Public API modules ──────────────────────────────────────────────
//
// The Cedar-parity surface lives in focused modules; everything a consumer
// needs is re-exported at the crate root below, so `dogwood_language::<T>`
// reaches the whole API. These modules are `pub` only so their rustdoc has a
// home; reach their contents through the crate-root re-exports.
pub mod authorize;
pub mod engine;
pub mod frontend;
pub mod leaf_map;
pub mod policy_schema;
pub mod policy_set;
pub mod policy_view;
pub mod service_schema;
pub mod syntax;
pub mod trace_api;
pub mod validator;

// ─── The embedded regression corpus (feature `corpus`) ───────────────
//
// Exposes the temporal regression cases (policy + schema + trace + expected
// verdicts) so an alternative engine can be checked against the same cases
// this crate's in-memory engine is validated against. Data only — not part of
// the authorization API.
#[cfg(feature = "corpus")]
pub mod corpus;

// ─── Crate-private implementation ────────────────────────────────────
//
// The lowering pipeline (`api`) and the modules it drives. Reached by
// consumers only through the re-exports above.
pub(crate) mod api;
pub(crate) mod ast;
pub(crate) mod cedarify;
mod deep_drop;
pub(crate) mod conformance;
pub(crate) mod error;
pub(crate) mod escape;
pub(crate) mod event_schema;
pub(crate) mod extension;
pub(crate) mod field_path;
pub(crate) mod identity;
pub(crate) mod informalize;
pub(crate) mod interpreter;
// The Lean frontend's bridge: the FFI, the request encoder, the result decoder
// and the shadow comparison (feature `lean-frontend`).
#[cfg(feature = "lean-frontend")]
pub(crate) mod lean_frontend;
pub(crate) mod macros;
pub(crate) mod parser;
pub(crate) mod render;
#[cfg(feature = "mcp-schema")]
pub(crate) mod schema;
pub(crate) mod typed_fields;
pub(crate) mod validate;

// ─── The public surface, re-exported at the crate root ───────────────

/// The default depth and node limits, and the options that set others; see
/// [`dogwood_syntax::DEFAULT_MAX_DEPTH`], [`dogwood_syntax::DEFAULT_MAX_NODES`],
/// [`ParseOptions::max_depth`], [`ParseOptions::max_nodes`], and
/// [`ParsedPolicySet::parse_with`] for the entry point that takes them.
pub use dogwood_syntax::{DEFAULT_MAX_DEPTH, DEFAULT_MAX_NODES, ParseOptions};

/// Test helpers measuring the generated parsers' recursion over a pair tree,
/// to check that the nesting scan over-approximates it. Exposed for tests
/// only.
#[doc(hidden)]
pub use crate::extension::temporal::parse::reentries as temporal_reentries;
#[doc(hidden)]
pub use crate::parser::policy_reentries;

/// The temporal grammar's operand-introducing keywords, which the nesting
/// scan counts in a temporal block. Exposed for tests only.
#[doc(hidden)]
pub use crate::extension::temporal::parse::NESTING_KEYWORDS as TEMPORAL_NESTING_KEYWORDS;

/// The **service-provided** schema half (macros, provider declarations, and
/// event-schema DSL) and its builder, plus the built-in default event schema
/// and macro library. The fixed, customer-independent inputs to lowering,
/// available up front (before any action schema).
pub use crate::service_schema::{
    DEFAULT_EVENT_SCHEMA, DEFAULT_MACROS, ServiceSchema, ServiceSchemaBuilder,
    UNPINNED_EVENT_SCHEMA,
};

/// Which implementation of the frontend lowers and validates a policy set: the
/// Rust frontend (the default), the Lean frontend (feature `lean-frontend`), or
/// both, compared. Selected with [`ServiceSchemaBuilder::frontend`].
pub use crate::frontend::{
    FRONTEND_ENV_VAR, Frontend, FrontendError, FrontendErrorKind, OnMismatch,
};

/// The **action-schema** half (a Cedar `.cedarschema`, or one generated from
/// an MCP tool manifest) — the per-customer input to lowering. Analog of
/// `cedar_policy::Schema`.
pub use crate::policy_schema::PolicySchema;

/// The two policy-set phases: [`ParsedPolicySet`] (parsed + macro-expanded,
/// pre-action-schema) and [`LoweredPolicySet`] (lowered to Cedar). The latter
/// is the analog of `cedar_policy::PolicySet` and the source of the compiled
/// Cedar artifacts for external-service interop. [`ParsedPolicy`] is the opaque per-policy
/// handle from [`ParsedPolicySet::policies`], for pre-lowering diagnostics.
/// [`lower_many`] lowers several policies independently and merges them into one set,
/// each under a validated [`Distincter`].
pub use crate::policy_set::{
    Distincter, LoweredPolicySet, ParsedPolicy, ParsedPolicySet, lower_many,
};

/// Stable policy identity (opt-in, additive): where a set's policy ids come
/// from ([`IdSource`], chosen with
/// [`ParsedPolicySet::with_ids`](crate::ParsedPolicySet::with_ids)).
pub use crate::policy_set::IdSource;

/// The semi-English informalization of a parsed policy (set), produced by
/// [`ParsedPolicy::informalize`](crate::policy_set::ParsedPolicy::informalize)
/// and [`ParsedPolicySet::informalize`](crate::policy_set::ParsedPolicySet::informalize).
pub use crate::informalize::{Informalization, Layout, Phrase};

/// The Dogwood-owned **scope view** returned by
/// [`ParsedPolicy::scope`](crate::policy_set::ParsedPolicy::scope): a
/// pre-lowering, read-only projection of a policy head. [`PolicyScope`] holds
/// the three scope constraints, mirroring the shapes `cedar_policy` uses for a
/// template's scope (entity leaves are [`cedar_policy::EntityUid`] /
/// [`cedar_policy::EntityTypeName`]; a `?principal` / `?resource` slot reads as
/// `None`), so crawling a scope needs no dependency on `cedar-policy-core` or
/// on Dogwood's internal AST.
pub use crate::policy_view::{
    ActionConstraint, PolicyScope, PrincipalConstraint, ResourceConstraint,
};

pub use crate::extension::temporal::construct_counts::TemporalConstructCounts;

/// A hoisted information-provider leaf and the types it carries, exposed by
/// [`LoweredPolicySet::provider_fields`](crate::LoweredPolicySet::provider_fields).
/// A consumer reimplementing the decision loop (rather than using
/// [`Authorizer`]) reads each field's `context.providers.<id>` key, the
/// [`Invocation`] to evaluate, and its resolved [`ProviderDecl`] (with the
/// [`Implementation`] / [`ParamType`] / [`MethodDecl`] it references).
/// ([`TemporalField`], the temporal counterpart, is re-exported alongside the
/// engine types.)
pub use crate::api::ProviderField;
pub use crate::extension::provider::ast::{Arg, Invocation};

/// The derived event signatures and their declared field paths/types, exposed
/// by [`LoweredPolicySet::event_signatures`](crate::LoweredPolicySet::event_signatures).
/// A client that validates, constructs, or introspects events reads these to
/// see every field an event of a given `(action, kind)` may carry — including
/// schema-injected fields (`caller*`, custom injected/pinned fields) that are
/// not part of the action's Cedar `context` — and the [`EventPin`]s correlating
/// those fields to request-side values (schema-agnostic: no field-naming
/// convention assumed).
pub use crate::api::{EventFieldPath, EventFieldType, EventPin, EventPinRoot, EventSignature};

/// A temporal leaf as a caller that lowers the policies elsewhere sends it to an
/// evaluator of temporal fields, and why a lowered set's leaves for an action
/// cannot be described
/// ([`LoweredPolicySet::temporal_slice`](crate::LoweredPolicySet::temporal_slice),
/// [`LoweredPolicySet::temporal_leaf_descriptors`](crate::LoweredPolicySet::temporal_leaf_descriptors)).
pub use crate::api::{SliceError, TemporalLeafDescriptor};
/// The information-provider declaration types. These make up the full
/// [`ProviderDeclarations`] tree and all have public fields and no
/// `#[non_exhaustive]`, so a caller can build declarations **directly** with
/// struct literals — the alternative to deserializing them from JSON via
/// [`ProviderDeclarations::from_json`] / [`ProviderDeclarations::from_json_file`].
/// [`ProviderDeclarations`] and [`ParamType`] implement `Default`; end their
/// literals in `..Default::default()` to stay source-compatible as fields are
/// added. Hand-built declarations are checked by
/// [`ServiceSchemaBuilder::build`](crate::ServiceSchemaBuilder::build).
pub use crate::extension::provider::declarations::{
    EntityTypeDecl, Implementation, MethodDecl, ParamType, ProviderDecl,
};
/// The specification's typed event signatures and entity schema (additive; see `typed_fields`).
pub use crate::typed_fields::{
    SpecCedarType, SpecEntities, SpecEntityType, SpecField, SpecFieldType, spec_entities,
};

/// Schema-aware validation. Analog of `cedar_policy::Validator` and its
/// result / finding types.
pub use crate::validator::{ValidationError, ValidationResult, ValidationWarning, Validator};

/// The stateful authorizer, its builder, and the decision it returns.
pub use crate::authorize::{
    Authorizer, AuthorizerBuilder, Decision, Diagnostics, DogwoodRuleRef, Response,
};

/// The pin rules an authorizer checks before it ingests an event (the mirror
/// rule, in its strict form by default), and why it rejects an event.
pub use crate::conformance::{MirrorRule, Rejection};

/// The position-free identity a decision reports: each supporting policy as a
/// [`PolicyRef`] (id and revision), each erroring policy as an
/// [`ErroringPolicy`], and the [`PolicySetVersion`] (generation and hash) the
/// decision was made under.
pub use crate::authorize::{ErroringPolicy, PolicyRef, PolicySetVersion};

/// The swappable decision and temporal-evaluation backends: the traits a
/// caller implements to replace local Cedar evaluation (e.g. with
/// an external Cedar authorization service) or in-memory temporal evaluation (e.g. with a
/// compiled, database-backed engine), the built-in defaults, and the
/// request/decision types the [`PolicyEngine`] exchanges.
pub use crate::engine::{
    ActionRef, ActionScope, AuthorizationDecision, AuthorizationOutcome, AuthorizationRequest,
    CedarPolicyEngine, DecisionRequestCache, ExtensionId, InMemoryTemporalEngine, PartitionKey,
    PolicyEngine, ProviderRequest, ProviderResolver, Temporal, TemporalBindings, TemporalEngine,
    TemporalField, decision_request, partition_value_key,
};

/// Precomputed temporal leaves needed by a decision. See
/// [`crate::leaf_map`] for the backend contract and conservative fallbacks.
pub use crate::leaf_map::DecisionLeafMap;

/// The parsed temporal condition AST — the tree hanging off every
/// [`TemporalField::condition`](crate::TemporalField). Re-exported **primarily
/// for reading** so an out-of-crate [`TemporalEngine`] (e.g. a compiler that
/// lowers each leaf to SQL) can recursively destructure a leaf's condition (the
/// nodes are also constructible — see below); without this the
/// node types are `pub(crate)` and a leaf's `condition` is an opaque,
/// `Debug`-only handle to any downstream crate.
///
/// The primary use is **reading**: a consumer matches on `Condition::kind` and
/// reads the node fields. When Dogwood produces the tree (via parsing + macro
/// expansion + checking) the post-expansion invariants hold — transient nodes
/// (`Call`/`SigilRef`/`Refine`, `ParamRef`/`BinderRef`) never appear and can be
/// treated as unreachable.
///
/// The node types are also **constructible** by a downstream crate (their fields
/// and variants are public), so an external client can build a `Condition` tree
/// programmatically — e.g. to feed an alternative engine. The one wrinkle is the
/// `span` field: the `Span` type itself is intentionally not part
/// of the public API (source-mapping is a crate-internal detail), so fill that
/// field with [`dummy_span`], which yields a placeholder span
/// without naming the type. A client that only *reads* a Dogwood-produced tree
/// ignores `.span` entirely. Constructing transient/invariant-violating nodes is
/// the caller's responsibility — Dogwood's own guarantees hold only for trees it
/// produced.
///
/// NOTE: this widens the public surface beyond the four lifecycle functions.
/// It is deliberately scoped to callers that consume the temporal AST, and is
/// kept in one module so it can be revisited as a unit.
pub mod temporal_ast {
    pub use crate::extension::temporal::ast::{
        AggExpr, AggExprKind, ArithOp, BinderSlot, CmpOp, Condition, ConditionKind, Interval,
        NamedArg, Predicate, Term, TimeUnit, Type, TypedBinder, WithinSpec,
    };

    /// **A lowered temporal leaf as text, and back**, for a caller that lowers
    /// a policy set in one place and evaluates its temporal leaves in another
    /// (see [`LoweredPolicySet::temporal_slice`](crate::LoweredPolicySet::temporal_slice)).
    ///
    /// [`condition_text`] prints a leaf's condition as lowering produced it
    /// (after macro expansion, before pin injection) in Dogwood's grammar,
    /// fully parenthesized; a binder macro expansion generated (`t$372`) is
    /// spelled `$t$372`, a spelling only [`parse_condition`] reads as that
    /// binder. [`parse_condition`] reads such a text back. For every condition
    /// `c` that [`condition_text`] prints, `parse_condition(&condition_text(&c)?)`
    /// is `c` up to the source spans ([`condition_text`] checks it, and returns
    /// an error rather than a text that would read back as another leaf), and
    /// printing that parse gives the same text again. [`parse_condition`] checks
    /// what it reads as a policy's temporal block is checked (bindings,
    /// closedness, evaluation order), and rejects what a lowered leaf cannot
    /// hold (a macro call or parameter, a refinement, a disjunction, an array
    /// constant).
    pub use crate::extension::temporal::text::{
        TextError, condition_text, parse_leaf_condition as parse_condition,
    };

    /// The text form of a field path, as [`NamedArg::name`] holds it: each
    /// segment escaped (`\` as `\\`, `.` as `\.`) and the segments joined by
    /// `.`, so `["input", "user.id"]` is `input.user\.id` and
    /// `["input", "user", "id"]` is `input.user.id`. A path of segments that
    /// hold neither `.` nor `\` is its plain dotted text. [`split`](field_path::split)
    /// inverts [`join`](field_path::join) on every non-empty path. Use these to
    /// build a [`NamedArg`] from a path, or to key a path by its text, rather
    /// than joining the segments with a plain `.`.
    pub mod field_path {
        pub use crate::field_path::{join, split};
    }
}

/// A JSON export of the frontend's parsed inputs and of its observables at
/// each stage boundary, for differential testing of another implementation of
/// the frontend. Behind the off-by-default feature `frontend-export`; not part
/// of the supported API.
#[cfg(feature = "frontend-export")]
#[doc(hidden)]
pub use crate::api::frontend_export;

/// The core event input (Dogwood's generalization of `cedar_policy::Request`)
/// and its builder, plus the runtime value type used for event fields.
pub use crate::interpreter::value::{Event, EventBuilder, Value};

/// Whole-trace `.log` replay conveniences.
pub use crate::trace_api::{parse_trace, replay_log};

/// Information-provider declarations (part of the service schema). Built from
/// JSON and supplied to [`ServiceSchemaBuilder::providers`].
pub use crate::extension::provider::declarations::ProviderDeclarations;

/// The construction error returned by the lowering phases
/// ([`ParsedPolicySet::parse`](crate::policy_set::ParsedPolicySet::parse) /
/// [`ParsedPolicySet::lower`](crate::policy_set::ParsedPolicySet::lower)) and
/// [`ServiceSchemaBuilder::build`], plus its self-rendering leaf types (so a
/// consumer can match a variant and inspect its located sub-errors). Each
/// spanned leaf carries its `.dw` source and renders its own underlined
/// snippet.
pub use crate::api::Error;
pub use crate::error::{
    CedarifyError, MacroError, ParseError, ParseErrors, PolicyIdError, PolicyIdErrorKind, SourceLoc,
};

/// A placeholder source span for programmatically-constructed
/// [`temporal_ast`] nodes (the `span` field's type is crate-private, so this is
/// how a downstream crate fills it without naming it). See [`dummy_span`] itself.
pub use crate::error::dummy_span;

/// The `cedar-policy` types that appear in Dogwood's public API, re-exported
/// so a consumer can name them — implement a [`PolicyEngine`], read the
/// artifacts from [`LoweredPolicySet::as_cedar`](crate::LoweredPolicySet::as_cedar) /
/// [`LoweredPolicySet::cedar_schema`](crate::LoweredPolicySet::cedar_schema), or
/// bridge a [`cedar::Request`](cedar_policy::Request) via
/// [`Event::from_request`](crate::Event::from_request) — **without** taking a
/// direct dependency on the `cedar-policy` crate (which would also have to be
/// version-matched to Dogwood's).
pub mod cedar {
    pub use cedar_policy::{Effect, Entities, EntityUid, PolicySet, Request, Schema};
}

/// MCP schema generation — a Dogwood action schema *is* an MCP tool
/// manifest; these turn one into the Cedar `.cedarschema` text fed to
/// [`PolicySchema::from_cedarschema_str`]. Requires the `mcp-schema` feature.
#[cfg(feature = "mcp-schema")]
pub use crate::schema::{DRUPE_TEMPLATE, mcp_to_cedar_schema, mcp_to_cedar_schema_with_template};
