//! Macro expansion pass.
//!
//! Runs after parsing and before validation/cedarify. Consumes the
//! [`PolicySet::defs`] and substitutes every macro call in the
//! policies' expressions and temporal blocks with the macro's body.
//!
//! The pass has two stages:
//!
//! 1. **Registry build + well-formedness.** Collect all macro definitions
//!    into a name-keyed table; reject duplicates and reserved names;
//!    walk each body to (a) reject macro-in-macro (any unresolved
//!    `Call` inside a body), (b) reject any `?p`/`$t` reference that
//!    doesn't name a declared parameter, (c) reject any plain identifier
//!    variable or binder in a `def temporal` body (see
//!    [`plain_ident_in_body`]), and (d) tag each parameter
//!    with whether it is used in a binder position somewhere in the
//!    body — at call sites such params must receive a single-identifier
//!    argument.
//!
//! 2. **Expansion walk.** Recursively transform every policy: each
//!    macro call is looked up, kind-checked against the call slot,
//!    arity-checked, binder-position args are checked to be
//!    single-identifiers, and the macro's body is substituted with
//!    fresh names for `$t` (gensym `<name>$<call-span-start>`).
//!    Any `?p`/`$t`/`SigilRef`/`Expr::ParamRef` that survives the walk
//!    outside a macro body is rejected (it can only come from source
//!    code that uses sigils at top level, which is not legal).
//!
//! Post-expansion: every `Call`, `ParamRef`, `BinderRef`, `SigilRef`,
//! `BinderSlot::{ParamRef, BinderRef}`, `WithinSpec::ParamRef`, and
//! unfolded `Refine` is gone — these nodes exist only to represent macro
//! syntax, and any one of them surviving expansion is **macro residue**.
//! The resulting `PolicySet` has `defs: Vec::new()` and ordinary
//! cedar/temporal ASTs; [`check_no_residue`] enforces the invariant for
//! temporal bodies.

use std::collections::BTreeMap;

use dogwood_syntax::{NodeBudget, ParseOptions};

use crate::ast::{Expr, ExprKind, MacroBody, MacroDef, MacroParam, PolicySet};
use crate::error::Span;
use crate::extension::temporal::ast::{
    self as tast, AggExpr, AggExprKind, BinderSlot, Call, CallArg, Condition, ConditionKind,
    NamedArg, Predicate, Sigil, Term, WithinSpec,
};

/// An error from the macro expansion pass.
#[derive(Debug, Clone)]
pub struct RawMacroError {
    pub message: String,
    pub span: Span,
}

impl std::fmt::Display for RawMacroError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for RawMacroError {}

/// The error for an expansion that would create more nodes than `limit`, the
/// node budget the policy set was parsed under.
fn budget_exceeded(limit: usize, span: Span) -> RawMacroError {
    err(
        format!("macro expansion exceeds the node budget of {limit}"),
        span,
    )
}

/// Charge `n` nodes to `budget`, or fail with [`budget_exceeded`] at `span`.
fn charge(budget: &mut NodeBudget, n: usize, span: Span) -> Result<(), RawMacroError> {
    budget
        .charge(n)
        .map_err(|_| budget_exceeded(budget.limit(), span))
}

/// Reject an expansion whose tree is deeper than `limit`, the depth limit the
/// policies were parsed under. Substituting an argument into a body adds their
/// depths, so a tree within the limit at parse time can exceed it once
/// expanded.
fn check_expanded_depth(depth: usize, limit: usize, span: Span) -> Result<(), RawMacroError> {
    if depth > limit {
        return Err(err(
            format!("macro expansion nested deeper than the limit of {limit}"),
            span,
        ));
    }
    Ok(())
}

fn err(message: impl Into<String>, span: Span) -> RawMacroError {
    RawMacroError {
        message: message.into(),
        span,
    }
}

/// Names that may not be used as a macro identifier — they would
/// either shadow Cedar built-ins (post-expansion call resolution would
/// be ambiguous) or temporal keywords (the grammar would never reach
/// the macro path). The temporal grammar already rejects most of these
/// as identifiers, so this list is the user-facing precaution.
const RESERVED_MACRO_NAMES: &[&str] = &[
    // Cedar built-in unary calls.
    "decimal", "datetime", "duration", "ip", // Temporal keywords / operators.
    "let", "in", "where", "for", "sum", "count", "tp", "formerly", "previous", "since",
    // Literals.
    "true", "false",
];

// ─── Public entry point ─────────────────────────────────────────────

/// Expand all macro calls in `ps` and consume `ps.defs`. After this
/// pass returns `Ok`, the AST contains no unresolved macro nodes and
/// `ps.defs` is empty; cedarify and the temporal evaluator may proceed
/// on the result without seeing macro syntax.
///
/// A namespace-qualified call (`Ns::Fn(args)`) is **not** a macro call — it is
/// an information-provider invocation (macros are single-segment by grammar) —
/// so expansion leaves that `Expr::Call` node intact for cedarify to hoist,
/// rather than rejecting it as an unknown macro.
///
/// Pass the options the set was parsed under. An expansion deeper than
/// [`max_depth`](dogwood_syntax::ParseOptions::max_depth) is an error, and so
/// is one that would create more than
/// [`max_nodes`](dogwood_syntax::ParseOptions::max_nodes) nodes for the whole
/// set, every condition of every policy together: each macro call charges its
/// body's nodes, and each paste of an argument charges the argument's nodes,
/// before the copy is made.
pub fn expand(ps: &mut PolicySet, options: &ParseOptions) -> Result<(), RawMacroError> {
    let mut registry = Registry::build(&ps.defs, options)?;
    #[cfg(test)]
    crate::api::stage_probe::enter("expand");
    for def in &ps.defs {
        check_def(def, &registry)?;
    }
    for policy in &mut ps.policies {
        for cond in &mut policy.conditions {
            expand_cedar_expr(&mut cond.body, &mut registry)?;
            // The one depth boundary for expansion: measure each finished
            // condition once. Mid-expansion trees may transiently exceed the
            // limit, and substitution clones them with the derived, recursive
            // `Clone`. What bounds that clone is call nesting times body depth:
            // calls nest only through brackets (at most `max_depth`), and no
            // body may contain a call (`check_def`), so a transient tree is at
            // most about `max_depth` squared deep, which fits a 2 MiB stack at
            // the default. A change that lets a body contain a call breaks
            // this bound.
            check_expanded_depth(
                crate::parser::expr_depth(&cond.body),
                registry.max_depth,
                cond.body.span,
            )?;
        }
    }
    ps.defs.clear();
    Ok(())
}

/// Validate a set of macro `defs` in isolation — reserved / duplicate names
/// (via [`Registry::build`]) and each body's well-formedness (via `check_def`)
/// — without expanding anything. Any error's `span` indexes the source `defs`
/// were parsed from.
///
/// This is the subset of [`expand`]'s checks that a `def` can fail on its own.
/// The pipeline runs it on a *macro library* before merging the library's defs
/// into a policy (see `crate::api::merge_macro_library`), so a library error is
/// caught — and rendered — against the library source, not the policy source.
/// After that, every error [`expand`] can still raise over the merged set is
/// necessarily policy-authored.
pub fn check_defs(defs: &[MacroDef]) -> Result<(), RawMacroError> {
    // Nothing is expanded, so nothing is charged to the node budget.
    let registry = Registry::build(defs, &ParseOptions::default())?;
    for def in defs {
        check_def(def, &registry)?;
    }
    Ok(())
}

// ─── Registry ───────────────────────────────────────────────────────

struct Registry<'a> {
    by_name: BTreeMap<String, &'a MacroDef>,
    /// The number of nodes in each macro's body, by name: what one call
    /// charges before its body is copied.
    body_nodes: BTreeMap<&'a str, usize>,
    /// What is left of the node budget for the policy set being expanded,
    /// shared by all its conditions.
    budget: NodeBudget,
    /// The depth no expansion may exceed.
    max_depth: usize,
}

impl<'a> Registry<'a> {
    fn build(defs: &'a [MacroDef], options: &ParseOptions) -> Result<Self, RawMacroError> {
        let mut by_name: BTreeMap<String, &MacroDef> = BTreeMap::new();
        for def in defs {
            if RESERVED_MACRO_NAMES.contains(&def.name.as_str()) {
                return Err(err(
                    format!(
                        "macro name `{}` is reserved (built-in or keyword); pick a different name",
                        def.name
                    ),
                    def.span,
                ));
            }
            if let Some(prev) = by_name.get(&def.name) {
                return Err(err(
                    format!(
                        "duplicate macro definition `{}` (previously defined at byte {})",
                        def.name, prev.span.start
                    ),
                    def.span,
                ));
            }
            by_name.insert(def.name.clone(), def);
        }
        let body_nodes = defs
            .iter()
            .map(|def| (def.name.as_str(), body_size(&def.body)))
            .collect();
        Ok(Registry {
            by_name,
            body_nodes,
            budget: NodeBudget::new(options.max_nodes),
            max_depth: options.max_depth,
        })
    }

    fn get(&self, name: &str) -> Option<&'a MacroDef> {
        self.by_name.get(name).copied()
    }

    /// Charge one call of `def`: its body's nodes, before the body is copied.
    fn charge_body(&mut self, def: &MacroDef, span: Span) -> Result<(), RawMacroError> {
        let nodes = self.body_nodes.get(def.name.as_str()).copied();
        let nodes = nodes.unwrap_or_else(|| body_size(&def.body));
        charge(&mut self.budget, nodes, span)
    }
}

/// The number of nodes in a macro body.
fn body_size(body: &MacroBody) -> usize {
    match body {
        MacroBody::Cedar(e) => crate::parser::expr_size(e),
        MacroBody::TemporalCondition(c) => crate::parser::condition_size(c),
        MacroBody::TemporalValue(t) => crate::parser::term_size(t),
    }
}

/// The number of nodes in a call-site argument, charged at each paste.
fn call_arg_size(arg: &CallArg) -> usize {
    match arg {
        CallArg::Condition(c) => crate::parser::condition_size(c),
        CallArg::Term(t) => crate::parser::term_size(t),
        CallArg::Within(_) => 0,
    }
}

// ─── Per-def well-formedness check ──────────────────────────────────

/// Validate a single macro definition's body:
///   * Every `?p` reference names a declared parameter.
///   * No nested macro calls (`Call` in any position is rejected).
fn check_def(def: &MacroDef, _registry: &Registry<'_>) -> Result<(), RawMacroError> {
    let declared: std::collections::BTreeSet<&str> =
        def.params.iter().map(|p| p.name.as_str()).collect();
    match &def.body {
        MacroBody::Cedar(e) => check_cedar_body(e, &declared)?,
        MacroBody::TemporalCondition(c) => check_temporal_condition_body(c, &declared)?,
        MacroBody::TemporalValue(t) => check_temporal_value_body(t, &declared, def.span)?,
    }
    Ok(())
}

/// Check a value body: each aggregation leaf is checked like an
/// aggregation body; arithmetic recurses; any other leaf term is checked
/// for stray/undeclared sigils. A term has no span of its own, so an error
/// there points at the definition (`def_span`).
fn check_temporal_value_body(
    t: &Term,
    declared: &std::collections::BTreeSet<&str>,
    def_span: Span,
) -> Result<(), RawMacroError> {
    match t {
        Term::Arith { left, right, .. } => {
            check_temporal_value_body(left, declared, def_span)?;
            check_temporal_value_body(right, declared, def_span)
        }
        Term::Agg(agg) => check_temporal_agg_body(agg, declared),
        other => check_temporal_term(other, declared, def_span),
    }
}

fn check_cedar_body(
    e: &Expr,
    declared: &std::collections::BTreeSet<&str>,
) -> Result<(), RawMacroError> {
    let span = e.span;
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) => Ok(()),
        // A cedar macro body may not contain a `temporal { … }` or
        // `provider { … }` block. Cedar substitution treats these
        // blocks as leaves and does not descend into their sub-language
        // ASTs, so any reference to a cedar macro parameter inside such
        // a block would survive the expansion pass and reach lowering
        // unresolved. Even a *self-contained* block (no sigils) would
        // be re-evaluated on every call site rather than hoisted once,
        // which is a misleading semantic surprise. Rather than wire up
        // cross-layer substitution or document the gotcha, we reject
        // both shapes here.
        ExprKind::Extension(ext) => {
            let (kind, ext_span) = match ext {
                crate::extension::Extension::Temporal(t) => ("temporal", t.span),
            };
            Err(err(
                format!(
                    "in `def cedar` body: a `{kind} {{ … }}` block is not allowed inside a \
                     cedar macro (cedar macro bodies must be pure cedar expressions; lift \
                     the block to the call site instead)"
                ),
                ext_span,
            ))
        }
        ExprKind::ParamRef { name } => {
            if !declared.contains(name.as_str()) {
                return Err(err(
                    format!(
                        "in `def cedar` body: `?{name}` does not name a declared parameter \
                         (declared: {})",
                        fmt_params(declared)
                    ),
                    span,
                ));
            }
            Ok(())
        }
        ExprKind::Call { name, .. } => Err(err(
            format!(
                "in `def cedar` body: macro-in-macro is not supported \
                 (call to `{name}` inside a macro body)"
            ),
            span,
        )),
        ExprKind::MethodCall { receiver, args, .. } => {
            check_cedar_body(receiver, declared)?;
            for a in args {
                check_cedar_body(a, declared)?;
            }
            Ok(())
        }
        ExprKind::UnaryApp { expr, .. } => check_cedar_body(expr, declared),
        ExprKind::BinaryApp { left, right, .. } => {
            check_cedar_body(left, declared)?;
            check_cedar_body(right, declared)
        }
        ExprKind::GetAttr { expr, .. } => check_cedar_body(expr, declared),
        ExprKind::HasAttr { expr, .. } => check_cedar_body(expr, declared),
        ExprKind::Like { expr, .. } => check_cedar_body(expr, declared),
        ExprKind::Is { expr, in_expr, .. } => {
            check_cedar_body(expr, declared)?;
            if let Some(e) = in_expr {
                check_cedar_body(e, declared)?;
            }
            Ok(())
        }
        ExprKind::IfThenElse {
            cond,
            then_expr,
            else_expr,
        } => {
            check_cedar_body(cond, declared)?;
            check_cedar_body(then_expr, declared)?;
            check_cedar_body(else_expr, declared)
        }
        ExprKind::Set(elems) => {
            for e in elems {
                check_cedar_body(e, declared)?;
            }
            Ok(())
        }
        ExprKind::Record(entries) => {
            for v in entries.values() {
                check_cedar_body(v, declared)?;
            }
            Ok(())
        }
    }
}

fn check_temporal_condition_body(
    c: &Condition,
    declared: &std::collections::BTreeSet<&str>,
) -> Result<(), RawMacroError> {
    match &c.kind {
        ConditionKind::And { left, right } => {
            check_temporal_condition_body(left, declared)?;
            check_temporal_condition_body(right, declared)
        }
        // Internal-only (pin-relativization) — a macro body can never
        // contain one (the parser has no `||`), but recurse defensively.
        ConditionKind::Or { left, right } => {
            check_temporal_condition_body(left, declared)?;
            check_temporal_condition_body(right, declared)
        }
        ConditionKind::Not { inner } => check_temporal_condition_body(inner, declared),
        ConditionKind::Formerly { within, body } => {
            check_within_in_body(within, declared, c.span)?;
            check_temporal_condition_body(body, declared)
        }
        ConditionKind::Previous { within, body } => {
            check_within_in_body(within, declared, c.span)?;
            check_temporal_condition_body(body, declared)
        }
        ConditionKind::Since {
            left,
            within,
            right,
            ..
        } => {
            check_within_in_body(within, declared, c.span)?;
            check_temporal_condition_body(left, declared)?;
            check_temporal_condition_body(right, declared)
        }
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                check_temporal_term(&arg.value, declared, c.span)?;
            }
            Ok(())
        }
        ConditionKind::Comparison { left, right, .. } => {
            check_temporal_term(left, declared, c.span)?;
            check_temporal_term(right, declared, c.span)
        }
        ConditionKind::Tp { var } => check_binder_slot(var, declared, c.span),
        ConditionKind::Exists { var, body } => {
            check_binder_slot(&var.slot, declared, c.span)?;
            check_temporal_condition_body(body, declared)
        }
        ConditionKind::SigilRef { sigil, name } => check_sigil_ref(*sigil, name, declared, c.span),
        // A field-injection refinement in a `def temporal` body: check the
        // base like any condition and each injected field's term like a
        // predicate arg (so a `?p` in an injected value is validated
        // against the declared parameters).
        ConditionKind::Refine { base, fields, .. } => {
            check_temporal_condition_body(base, declared)?;
            for arg in fields {
                check_temporal_term(&arg.value, declared, c.span)?;
            }
            Ok(())
        }
        ConditionKind::Call { .. } => Err(err(
            "in `def temporal` body: macro-in-macro is not supported".to_string(),
            c.span,
        )),
    }
}

fn check_temporal_agg_body(
    a: &AggExpr,
    declared: &std::collections::BTreeSet<&str>,
) -> Result<(), RawMacroError> {
    match &a.kind {
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            check_binder_slot(bound_var, declared, a.span)?;
            for v in for_vars {
                check_binder_slot(&v.slot, declared, a.span)?;
            }
            check_temporal_condition_body(body, declared)
        }
        AggExprKind::Count { for_vars, body } => {
            for v in for_vars {
                check_binder_slot(&v.slot, declared, a.span)?;
            }
            check_temporal_condition_body(body, declared)
        }
        AggExprKind::Call { .. } => Err(err(
            "in `def temporal` body: macro-in-macro is not supported".to_string(),
            a.span,
        )),
    }
}

fn check_temporal_term(
    t: &Term,
    declared: &std::collections::BTreeSet<&str>,
    span: Span,
) -> Result<(), RawMacroError> {
    match t {
        Term::ParamRef(name) => {
            if !declared.contains(name.as_str()) {
                return Err(err(
                    format!(
                        "in `def temporal` body: `?{name}` does not name a declared parameter \
                         (declared: {})",
                        fmt_params(declared)
                    ),
                    span,
                ));
            }
            Ok(())
        }
        // `$t` in term position: any name is accepted at definition
        // time; uses are tied together by name (the gensym substitution
        // at expansion renames all occurrences of one name uniformly).
        Term::BinderRef(_) => Ok(()),
        Term::Array(items) => {
            for it in items {
                check_temporal_term(it, declared, span)?;
            }
            Ok(())
        }
        // An aggregate term (e.g. `count for … where φ` in a macro body): its
        // binders and `where` body are checked like an aggregation body.
        Term::Agg(agg) => check_temporal_agg_body(agg, declared),
        Term::Arith { left, right, .. } => {
            check_temporal_term(left, declared, span)?;
            check_temporal_term(right, declared, span)
        }
        Term::Var(name) => Err(plain_ident_in_body(name, span)),
        _ => Ok(()),
    }
}

/// A plain identifier in a `def temporal` body is unhygienic either way it
/// resolves: as a binder, it is kept as written at expansion, so it captures
/// a same-named variable in a spliced call-site argument; as a free variable,
/// it binds to whatever same-named variable the call site has in scope. Both
/// silently change the meaning of the expanded policy, so the body must spell
/// a macro-internal variable `$x` (gensym-renamed per call) or take it as a
/// `?x` parameter (named by the caller).
fn plain_ident_in_body(name: &str, span: Span) -> RawMacroError {
    err(
        format!(
            "in `def temporal` body: plain identifier `{name}` is not allowed, because \
             expansion does not rename it and it can capture or bind a call-site variable; \
             write `${name}` for a variable the macro binds itself, or declare a `?{name}` \
             parameter for a variable the caller names"
        ),
        span,
    )
}

fn check_binder_slot(
    s: &BinderSlot,
    declared: &std::collections::BTreeSet<&str>,
    span: Span,
) -> Result<(), RawMacroError> {
    match s {
        BinderSlot::Name(name) => Err(plain_ident_in_body(name, span)),
        BinderSlot::ParamRef(name) => {
            if !declared.contains(name.as_str()) {
                return Err(err(
                    format!(
                        "in `def temporal` body: `?{name}` does not name a declared parameter \
                         (declared: {})",
                        fmt_params(declared)
                    ),
                    span,
                ));
            }
            Ok(())
        }
        BinderSlot::BinderRef(_) => Ok(()),
    }
}

fn check_within_in_body(
    w: &WithinSpec,
    declared: &std::collections::BTreeSet<&str>,
    span: Span,
) -> Result<(), RawMacroError> {
    match w {
        WithinSpec::Concrete(_) => Ok(()),
        WithinSpec::ParamRef(name) => {
            if !declared.contains(name.as_str()) {
                return Err(err(
                    format!(
                        "in `def temporal` body: `?{name}` does not name a declared parameter \
                         (declared: {})",
                        fmt_params(declared)
                    ),
                    span,
                ));
            }
            Ok(())
        }
    }
}

fn check_sigil_ref(
    sigil: Sigil,
    name: &str,
    declared: &std::collections::BTreeSet<&str>,
    span: Span,
) -> Result<(), RawMacroError> {
    match sigil {
        Sigil::Param => {
            if !declared.contains(name) {
                return Err(err(
                    format!(
                        "in `def temporal` body: `?{name}` does not name a declared parameter \
                         (declared: {})",
                        fmt_params(declared)
                    ),
                    span,
                ));
            }
            Ok(())
        }
        Sigil::Binder => Ok(()),
    }
}

fn fmt_params(declared: &std::collections::BTreeSet<&str>) -> String {
    declared
        .iter()
        .map(|p| format!("?{p}"))
        .collect::<Vec<_>>()
        .join(", ")
}

// ─── Cedar expansion walk ───────────────────────────────────────────

/// Recursively expand calls in a cedar expression. Substituted macro
/// bodies contain no nested `Call` nodes (the well-formedness check
/// rejects macro-in-macro), so the walk doesn't need a depth flag.
fn expand_cedar_expr(e: &mut Expr, registry: &mut Registry<'_>) -> Result<(), RawMacroError> {
    let span = e.span;
    match &mut e.kind {
        ExprKind::Call { name, args } => {
            // Recursively expand the args first.
            for a in args.iter_mut() {
                expand_cedar_expr(a, registry)?;
            }
            // A namespace-qualified call (`Ns::Fn(args)`) is an information-
            // provider invocation, not a macro: macros are single-segment by
            // grammar, so a `::` name can only be a provider. Leave the `Call`
            // node in place (args already expanded) for cedarify to recognize
            // and hoist to `context.providers.<name>`; if the provider is
            // undeclared, validation reports it (cedarify does not fail the
            // parse). This is a structural check mirroring MFOTL, so an
            // undeclared provider surfaces as a friendly validation error
            // rather than a fatal "unknown macro".
            if name.contains("::") {
                return Ok(());
            }
            // Resolve the call.
            let def = registry.get(name).ok_or_else(|| {
                err(
                    format!(
                        "unknown function or macro `{name}` \
                         (not a Cedar built-in and not a declared macro)"
                    ),
                    span,
                )
            })?;
            let body = match &def.body {
                MacroBody::Cedar(e) => e,
                MacroBody::TemporalCondition(_) | MacroBody::TemporalValue(_) => {
                    return Err(err(
                        format!(
                            "macro `{name}` is a temporal macro and cannot be called in a \
                             cedar expression position"
                        ),
                        span,
                    ));
                }
            };
            check_arity(def, args.len(), span)?;
            registry.charge_body(def, span)?;
            let substituted =
                substitute_cedar(body.clone(), def, args, span, &mut registry.budget)?;
            *e = substituted;
            Ok(())
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            // A deferred (non-Cedar-builtin) method — potentially a provider
            // output method. Not a macro call itself: just expand the receiver
            // and arguments in place; cedarify resolves the method against the
            // provider declarations. (The receiver may bottom out at a provider
            // `Call`, which the arm above leaves in place.)
            expand_cedar_expr(receiver, registry)?;
            for a in args.iter_mut() {
                expand_cedar_expr(a, registry)?;
            }
            Ok(())
        }
        ExprKind::ParamRef { name } => {
            // A `?p` outside a macro body is a stray reference. (`?principal`
            // and `?resource` were already turned into `Slot`; only
            // generic-name references reach here.)
            Err(err(
                format!("stray macro parameter reference `?{name}` outside a macro body"),
                span,
            ))
        }
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) => Ok(()),
        ExprKind::Extension(ext) => expand_extension(ext, registry),
        ExprKind::UnaryApp { expr, .. } => expand_cedar_expr(expr, registry),
        ExprKind::BinaryApp { left, right, .. } => {
            expand_cedar_expr(left, registry)?;
            expand_cedar_expr(right, registry)
        }
        ExprKind::GetAttr { expr, .. } => expand_cedar_expr(expr, registry),
        ExprKind::HasAttr { expr, .. } => expand_cedar_expr(expr, registry),
        ExprKind::Like { expr, .. } => expand_cedar_expr(expr, registry),
        ExprKind::Is { expr, in_expr, .. } => {
            expand_cedar_expr(expr, registry)?;
            if let Some(e) = in_expr {
                expand_cedar_expr(e, registry)?;
            }
            Ok(())
        }
        ExprKind::IfThenElse {
            cond,
            then_expr,
            else_expr,
        } => {
            expand_cedar_expr(cond, registry)?;
            expand_cedar_expr(then_expr, registry)?;
            expand_cedar_expr(else_expr, registry)
        }
        ExprKind::Set(elems) => {
            for el in elems.iter_mut() {
                expand_cedar_expr(el, registry)?;
            }
            Ok(())
        }
        ExprKind::Record(entries) => {
            for v in entries.values_mut() {
                expand_cedar_expr(v, registry)?;
            }
            Ok(())
        }
    }
}

fn expand_extension(
    ext: &mut crate::extension::Extension,
    registry: &mut Registry<'_>,
) -> Result<(), RawMacroError> {
    use crate::extension::Extension;
    match ext {
        Extension::Temporal(t) => {
            let span = t.span;
            // The walk's errors carry spans relative to the block's body (a
            // macro body's errors point at its call): rebase them into the
            // source.
            let rebase = |e: RawMacroError| RawMacroError {
                span: e.span.rebased(span.start),
                ..e
            };
            expand_temporal_condition(&mut t.condition, registry).map_err(rebase)?;
            check_expanded_depth(
                crate::parser::condition_depth(&t.condition),
                registry.max_depth,
                span,
            )?;
            // The structural backstop: no macro residue may survive
            // expansion. Each position-specific check in the walk above
            // should already have replaced or rejected every call and
            // sigil; a position missing from that enumeration would
            // otherwise reach the evaluator's panic arms.
            check_no_residue(&t.condition).map_err(rebase)?;
            // After expansion, re-run the temporal binding check on the
            // resolved body. (`Temporal::parse` skips it for bodies with
            // sigils; now that they're substituted, the check is
            // meaningful again.)
            crate::extension::temporal::check::check_condition(
                &t.condition,
                &std::collections::BTreeSet::new(),
            )
            .and_then(|()| crate::extension::temporal::check::check_leaf_closed(&t.condition))
            .and_then(|()| crate::extension::temporal::check::check_demands(&t.condition))
            // EXPERIMENTAL-ARITHMETIC (see `reject_arithmetic_unless_enabled`):
            // a macro body can carry arithmetic the parse-time gate never saw.
            .and_then(|()| {
                crate::extension::temporal::check::reject_arithmetic_unless_enabled(&t.condition)
            })
            .map_err(|e| {
                err(
                    format!("temporal binding check failed after expansion: {e}"),
                    span,
                )
            })?;
            Ok(())
        }
    }
}

// ─── Post-expansion residue sweep ───────────────────────────────────

/// Verify the expanded temporal condition carries no **macro residue**:
/// an AST node that exists only to represent macro syntax and that the
/// expansion walk must therefore replace or consume — an unexpanded
/// call (`ConditionKind::Call`, `AggExprKind::Call`), a `?p`/`$t` sigil
/// reference in any position (condition, term, binder slot, `within`),
/// or an unfolded field-injection refinement. Downstream stages assume
/// these nodes are gone (see the module doc's post-expansion contract);
/// the evaluator's arms for them are panics. Anything caught here
/// slipped past the position-specific checks in the expansion walk —
/// the sweep turns such a gap into a validation error instead of an
/// evaluator panic (the "expansion did not run" arms in
/// `interpreter/eval.rs`).
fn check_no_residue(c: &Condition) -> Result<(), RawMacroError> {
    match &c.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            check_no_residue(left)?;
            check_no_residue(right)
        }
        ConditionKind::Not { inner } => check_no_residue(inner),
        ConditionKind::Formerly { within, body } | ConditionKind::Previous { within, body } => {
            check_no_residue_within(within, c.span)?;
            check_no_residue(body)
        }
        ConditionKind::Since {
            left,
            within,
            right,
            ..
        } => {
            check_no_residue_within(within, c.span)?;
            check_no_residue(left)?;
            check_no_residue(right)
        }
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                check_no_residue_term(&arg.value, c.span)?;
            }
            Ok(())
        }
        ConditionKind::Comparison { left, right, .. } => {
            check_no_residue_term(left, c.span)?;
            check_no_residue_term(right, c.span)
        }
        ConditionKind::Tp { var } => check_no_residue_slot(var, c.span),
        ConditionKind::Exists { var, body } => {
            check_no_residue_slot(&var.slot, c.span)?;
            check_no_residue(body)
        }
        ConditionKind::Call(call) => Err(residue(
            format!("unexpanded macro call `{}`", call.name),
            c.span,
        )),
        ConditionKind::SigilRef { sigil, name } => {
            let ch = match sigil {
                Sigil::Param => "?",
                Sigil::Binder => "$",
            };
            Err(residue(
                format!("unsubstituted reference `{ch}{name}`"),
                c.span,
            ))
        }
        ConditionKind::Refine { .. } => Err(residue(
            "an unfolded field-injection refinement".to_string(),
            c.span,
        )),
    }
}

fn residue(what: String, span: Span) -> RawMacroError {
    err(format!("macro residue survived expansion: {what}"), span)
}

fn check_no_residue_agg(a: &AggExpr) -> Result<(), RawMacroError> {
    match &a.kind {
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            check_no_residue_slot(bound_var, a.span)?;
            for v in for_vars.iter() {
                check_no_residue_slot(&v.slot, a.span)?;
            }
            check_no_residue(body)
        }
        AggExprKind::Count { for_vars, body } => {
            for v in for_vars.iter() {
                check_no_residue_slot(&v.slot, a.span)?;
            }
            check_no_residue(body)
        }
        AggExprKind::Call(call) => Err(residue(
            format!("unexpanded macro call `{}`", call.name),
            a.span,
        )),
    }
}

fn check_no_residue_term(t: &Term, span: Span) -> Result<(), RawMacroError> {
    match t {
        Term::ParamRef(name) => Err(residue(format!("unsubstituted reference `?{name}`"), span)),
        Term::BinderRef(name) => Err(residue(format!("unsubstituted reference `${name}`"), span)),
        Term::Array(items) => {
            for it in items {
                check_no_residue_term(it, span)?;
            }
            Ok(())
        }
        Term::Agg(agg) => check_no_residue_agg(agg),
        Term::Arith { left, right, .. } => {
            check_no_residue_term(left, span)?;
            check_no_residue_term(right, span)
        }
        _ => Ok(()),
    }
}

fn check_no_residue_slot(s: &BinderSlot, span: Span) -> Result<(), RawMacroError> {
    let (ch, name) = match s {
        BinderSlot::Name(_) => return Ok(()),
        BinderSlot::ParamRef(name) => ("?", name),
        BinderSlot::BinderRef(name) => ("$", name),
    };
    Err(residue(
        format!("unsubstituted reference `{ch}{name}` in a binder position"),
        span,
    ))
}

fn check_no_residue_within(w: &WithinSpec, span: Span) -> Result<(), RawMacroError> {
    match w {
        WithinSpec::Concrete(_) => Ok(()),
        WithinSpec::ParamRef(name) => Err(residue(
            format!("unsubstituted reference `?{name}` in a `within` position"),
            span,
        )),
    }
}

// ─── Cedar substitution ─────────────────────────────────────────────

fn check_arity(def: &MacroDef, got: usize, span: Span) -> Result<(), RawMacroError> {
    if def.params.len() != got {
        return Err(err(
            format!(
                "macro `{}` expects {} argument(s), got {got}",
                def.name,
                def.params.len()
            ),
            span,
        ));
    }
    Ok(())
}

/// The substitution for one Cedar macro call: each parameter's argument and
/// its node count, and the budget each paste is charged to.
struct CedarSubst<'a> {
    args: BTreeMap<&'a str, (&'a Expr, usize)>,
    budget: &'a mut NodeBudget,
    call_span: Span,
}

fn substitute_cedar(
    mut body: Expr,
    def: &MacroDef,
    args: &[Expr],
    call_span: Span,
    budget: &mut NodeBudget,
) -> Result<Expr, RawMacroError> {
    let args = def
        .params
        .iter()
        .zip(args.iter())
        .map(|(p, a)| (p.name.as_str(), (a, crate::parser::expr_size(a))))
        .collect();
    let mut map = CedarSubst {
        args,
        budget,
        call_span,
    };
    subst_cedar_expr(&mut body, &mut map)?;
    Ok(body)
}

fn subst_cedar_expr(e: &mut Expr, map: &mut CedarSubst<'_>) -> Result<(), RawMacroError> {
    if let ExprKind::ParamRef { name } = &e.kind
        && let Some(&(arg, nodes)) = map.args.get(name.as_str())
    {
        // Charge the copy before making it: a body that mentions a parameter
        // twice, called on its own result, doubles the tree at every level.
        charge(map.budget, nodes, map.call_span)?;
        // Splice the call-site argument verbatim — it keeps its own `.dw`
        // span, which is the precise source location for this sub-expression.
        *e = arg.clone();
        return Ok(());
    }
    let span = e.span;
    match &mut e.kind {
        ExprKind::ParamRef { name } => Err(err(
            format!("unbound macro parameter `?{name}` in macro body"),
            span,
        )),
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Extension(_) => Ok(()),
        ExprKind::Call { args, .. } => {
            for a in args.iter_mut() {
                subst_cedar_expr(a, map)?;
            }
            Ok(())
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            subst_cedar_expr(receiver, map)?;
            for a in args.iter_mut() {
                subst_cedar_expr(a, map)?;
            }
            Ok(())
        }
        ExprKind::UnaryApp { expr, .. } => subst_cedar_expr(expr, map),
        ExprKind::BinaryApp { left, right, .. } => {
            subst_cedar_expr(left, map)?;
            subst_cedar_expr(right, map)
        }
        ExprKind::GetAttr { expr, .. } => subst_cedar_expr(expr, map),
        ExprKind::HasAttr { expr, .. } => subst_cedar_expr(expr, map),
        ExprKind::Like { expr, .. } => subst_cedar_expr(expr, map),
        ExprKind::Is { expr, in_expr, .. } => {
            subst_cedar_expr(expr, map)?;
            if let Some(e) = in_expr {
                subst_cedar_expr(e, map)?;
            }
            Ok(())
        }
        ExprKind::IfThenElse {
            cond,
            then_expr,
            else_expr,
        } => {
            subst_cedar_expr(cond, map)?;
            subst_cedar_expr(then_expr, map)?;
            subst_cedar_expr(else_expr, map)
        }
        ExprKind::Set(elems) => {
            for el in elems.iter_mut() {
                subst_cedar_expr(el, map)?;
            }
            Ok(())
        }
        ExprKind::Record(entries) => {
            for v in entries.values_mut() {
                subst_cedar_expr(v, map)?;
            }
            Ok(())
        }
    }
}

// ─── Field-injection refinement folding ─────────────────────────────

/// Describe a condition's shape for a `Refine`-base error message.
fn condition_shape(c: &Condition) -> &'static str {
    match &c.kind {
        ConditionKind::And { .. } => "a conjunction (`&&`)",
        ConditionKind::Or { .. } => "a disjunction (internal)",
        ConditionKind::Not { .. } => "a negation (`!`)",
        ConditionKind::Formerly { .. } => "a `formerly` operator",
        ConditionKind::Previous { .. } => "a `previous` operator",
        ConditionKind::Since { .. } => "a `since` operator",
        ConditionKind::Comparison { .. } => "a comparison",
        ConditionKind::Exists { .. } => "an `exists` binder",
        ConditionKind::Tp { .. } => "a `tp(…)`",
        ConditionKind::Predicate(_) => "a predicate",
        ConditionKind::Call(_) => "an unexpanded macro call",
        ConditionKind::SigilRef { .. } => "an unresolved macro parameter",
        ConditionKind::Refine { .. } => "a refinement",
    }
}

/// Fold a `Refine` node whose `base` has already been fully resolved
/// (both the macro-substitution path and the direct-write path resolve
/// `base` before calling here). The base must be a single [`Predicate`];
/// its `args` gain the injected `fields` (append = conjoin, so a same-named
/// field is ANDed against the event field by the evaluator). The `Refine`
/// node is replaced in place by the augmented predicate.
///
/// `base` and `fields` are moved out of the original `Refine` by the
/// caller (via `std::mem::take` on the `Condition`), so this takes them by
/// value and returns the folded `Condition`.
fn fold_refine(
    base: Condition,
    fields: Vec<NamedArg>,
    span: Span,
) -> Result<Condition, RawMacroError> {
    let base_span = base.span;
    match base.into_kind() {
        ConditionKind::Predicate(mut p) => {
            p.args.extend(fields);
            Ok(Condition {
                span: base_span,
                kind: ConditionKind::Predicate(p),
            })
        }
        other => Err(err(
            format!(
                "a `{{ … }}` field-injection applies only to a single predicate, \
                 but the refined term is {}",
                condition_shape(&Condition {
                    span: base_span,
                    kind: other,
                })
            ),
            span,
        )),
    }
}

/// Take a `Refine`'s `base` and `fields` out of a `Condition`, leaving a
/// harmless placeholder behind. Used by both fold paths so the borrow of
/// `c` can be released before rebuilding it.
fn take_refine(c: &mut Condition) -> Option<(Condition, Vec<NamedArg>, Span)> {
    match &mut c.kind {
        ConditionKind::Refine { base, fields, span } => {
            let span = *span;
            let base = std::mem::replace(
                base.as_mut(),
                Condition {
                    span,
                    kind: ConditionKind::Predicate(Predicate {
                        span,
                        namespace: Vec::new(),
                        action: String::new(),
                        kind: String::new(),
                        args: Vec::new(),
                    }),
                },
            );
            let fields = std::mem::take(fields);
            Some((base, fields, span))
        }
        _ => None,
    }
}

// ─── Temporal expansion ─────────────────────────────────────────────

fn expand_temporal_condition(
    c: &mut Condition,
    registry: &mut Registry<'_>,
) -> Result<(), RawMacroError> {
    match &mut c.kind {
        ConditionKind::And { left, right } => {
            expand_temporal_condition(left, registry)?;
            expand_temporal_condition(right, registry)
        }
        // Internal-only (pin-relativization); never present at expansion
        // time (the rewrite runs after expansion), but recurse defensively.
        ConditionKind::Or { left, right } => {
            expand_temporal_condition(left, registry)?;
            expand_temporal_condition(right, registry)
        }
        ConditionKind::Not { inner } => expand_temporal_condition(inner, registry),
        ConditionKind::Formerly { within, body } => {
            check_concrete_within(within, c.span)?;
            expand_temporal_condition(body, registry)
        }
        ConditionKind::Previous { within, body } => {
            check_concrete_within(within, c.span)?;
            expand_temporal_condition(body, registry)
        }
        ConditionKind::Since {
            left,
            within,
            right,
            ..
        } => {
            check_concrete_within(within, c.span)?;
            expand_temporal_condition(left, registry)?;
            expand_temporal_condition(right, registry)
        }
        // A predicate's arg values may carry a stray macro sigil
        // (`P{f: ?x}` / `P{f: $t}`) if a macro leaked one; reject here,
        // like in the exists case.
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                check_concrete_term(&arg.value, c.span, "predicate-argument")?;
            }
            Ok(())
        }
        // `tp(?x)` / `tp($t)` — the timepoint binder may be a stray sigil.
        ConditionKind::Tp { var } => check_concrete_slot(var, c.span),
        // A comparison operand may be an aggregate that is itself a macro
        // call (`(sum_formerly(…)) == n`) or wraps a macro body; expand
        // each operand.
        ConditionKind::Comparison { left, right, .. } => {
            expand_temporal_operand(left, registry, c.span)?;
            expand_temporal_operand(right, registry, c.span)
        }
        ConditionKind::Exists { var, body } => {
            check_concrete_slot(&var.slot, c.span)?;
            expand_temporal_condition(body, registry)
        }
        ConditionKind::Call(call) => {
            // Recursively expand args first.
            let call = std::mem::replace(
                call,
                Call {
                    span: c.span,
                    name: String::new(),
                    args: Vec::new(),
                },
            );
            let expanded = expand_temporal_call_to_condition(call, registry)?;
            *c = expanded;
            Ok(())
        }
        ConditionKind::SigilRef { sigil, name } => Err(err(
            format!(
                "stray {} reference `{}{name}` outside a macro body",
                match sigil {
                    Sigil::Param => "macro parameter",
                    Sigil::Binder => "macro binder",
                },
                match sigil {
                    Sigil::Param => "?",
                    Sigil::Binder => "$",
                }
            ),
            c.span,
        )),
        // A direct-write refinement `P::kind{a}{b}` (no macro). Expand the
        // base first (folding away any nested refinement / macro call it
        // contains), then conjoin the injected fields onto the resolved
        // predicate.
        ConditionKind::Refine { base, .. } => {
            expand_temporal_condition(base, registry)?;
            let (base, fields, span) = take_refine(c).expect("c is a Refine");
            *c = fold_refine(base, fields, span)?;
            Ok(())
        }
    }
}

fn expand_temporal_agg(a: &mut AggExpr, registry: &mut Registry<'_>) -> Result<(), RawMacroError> {
    match &mut a.kind {
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            check_concrete_slot(bound_var, a.span)?;
            for v in for_vars.iter() {
                check_concrete_slot(&v.slot, a.span)?;
            }
            expand_temporal_condition(body, registry)
        }
        AggExprKind::Count { for_vars, body } => {
            for v in for_vars.iter() {
                check_concrete_slot(&v.slot, a.span)?;
            }
            expand_temporal_condition(body, registry)
        }
        // A value-macro call is intercepted one level up, at the operand
        // term ([`expand_temporal_operand`]): its body may be arithmetic,
        // which an `AggExpr` slot cannot hold, so the whole `Term` is
        // replaced there. Post-parse, an `AggExprKind::Call` exists only
        // as a direct operand term, so this arm is unreachable.
        AggExprKind::Call(call) => unreachable!(
            "value-macro call `{}` reached expand_temporal_agg — operand-level \
             interception did not run",
            call.name
        ),
    }
}

/// Expand a comparison-operand term: an aggregate term is expanded like an
/// aggregation (resolving an aggregate-valued macro call); a bare macro sigil
/// (`?p` / `$t`) in operand position outside a macro body is a stray reference
/// and rejected here, exactly as [`check_concrete_slot`] rejects one in binder
/// position and [`check_concrete_within`] in `within` position. Without this,
/// an unexpanded operand sigil would survive validation and then panic the
/// evaluator at authorize time (`resolve_term`) — a validated policy crashing
/// the authorizer. Any other term carries no macro condition/aggregate.
fn expand_temporal_operand(
    t: &mut Term,
    registry: &mut Registry<'_>,
    span: Span,
) -> Result<(), RawMacroError> {
    match t {
        // A value-macro call replaces the whole term: its body may be
        // arithmetic (`a() - b()` inlined), which cannot live inside an
        // `AggExpr`. Splicing the body's `Term` node under the enclosing
        // tree keeps precedence exact with no parenthesization step —
        // `2 * pending()` becomes `Mul(2, <body tree>)`. The call is
        // cloned: expansion is a one-time pass and a `Call` is small.
        Term::Agg(agg) if matches!(agg.kind, AggExprKind::Call(_)) => {
            let AggExprKind::Call(call) = &agg.kind else {
                unreachable!("just matched AggExprKind::Call")
            };
            let call = call.clone();
            *t = expand_temporal_call_to_value(call, registry)?;
            Ok(())
        }
        Term::Agg(agg) => expand_temporal_agg(agg, registry),
        // A compound operand: expand each side (either may be an
        // aggregate-valued macro call or carry a stray sigil).
        Term::Arith { left, right, .. } => {
            expand_temporal_operand(left, registry, span)?;
            expand_temporal_operand(right, registry, span)
        }
        // A term has no span of its own: the error points at the comparison.
        Term::ParamRef(p) => Err(err(
            format!(
                "stray macro parameter reference `?{p}` in a comparison-operand position \
                 outside a macro body"
            ),
            span,
        )),
        Term::BinderRef(b) => Err(err(
            format!(
                "stray macro binder reference `${b}` in a comparison-operand position \
                 outside a macro body"
            ),
            span,
        )),
        Term::Array(_) => check_concrete_term(t, span, "comparison-operand"),
        _ => Ok(()),
    }
}

fn check_concrete_within(w: &WithinSpec, span: Span) -> Result<(), RawMacroError> {
    match w {
        WithinSpec::Concrete(_) => Ok(()),
        WithinSpec::ParamRef(p) => Err(err(
            format!(
                "stray macro parameter reference `?{p}` in a `within` position outside a macro body"
            ),
            span,
        )),
    }
}

fn check_concrete_slot(s: &BinderSlot, span: Span) -> Result<(), RawMacroError> {
    match s {
        BinderSlot::Name(_) => Ok(()),
        BinderSlot::ParamRef(p) => Err(err(
            format!(
                "stray macro parameter reference `?{p}` in a binder position outside a macro body"
            ),
            span,
        )),
        BinderSlot::BinderRef(b) => Err(err(
            format!(
                "stray macro binder reference `${b}` in a binder position outside a macro body"
            ),
            span,
        )),
    }
}

/// Reject a stray macro sigil (`?p` / `$t`) in a term outside a macro body,
/// exactly as [`check_concrete_slot`] does for binder positions and
/// [`check_concrete_within`] for `within` positions. Recurses into arrays and
/// arithmetic so a sigil nested inside `[?x]` is caught too. An aggregate is
/// never a legal predicate-argument or array-element value. `position` names
/// where the term sits, for the error message (`"predicate-argument"` or
/// `"comparison-operand"`).
fn check_concrete_term(t: &Term, span: Span, position: &str) -> Result<(), RawMacroError> {
    match t {
        Term::ParamRef(p) => Err(err(
            format!(
                "stray macro parameter reference `?{p}` in a {position} position \
                 outside a macro body"
            ),
            span,
        )),
        Term::BinderRef(b) => Err(err(
            format!(
                "stray macro binder reference `${b}` in a {position} position \
                 outside a macro body"
            ),
            span,
        )),
        Term::Array(items) => {
            for it in items {
                check_concrete_term(it, span, position)?;
            }
            Ok(())
        }
        Term::Arith { left, right, .. } => {
            check_concrete_term(left, span, position)?;
            check_concrete_term(right, span, position)
        }
        // Same text as `check`'s comparison-operand-only rule, which would
        // reject this placement later anyway.
        Term::Agg(_) => Err(err(
            "an aggregate (`sum`/`count`) may appear only as the immediate operand \
             of a comparison, not as a predicate-argument value or nested in another \
             term",
            span,
        )),
        _ => Ok(()),
    }
}

// ─── Temporal call resolution + substitution ────────────────────────

fn expand_temporal_call_to_condition(
    mut call: Call,
    registry: &mut Registry<'_>,
) -> Result<Condition, RawMacroError> {
    // Resolve the macro.
    let def = registry.get(&call.name).ok_or_else(|| {
        err(
            format!("unknown macro `{}` (no declared `def temporal`)", call.name),
            call.span,
        )
    })?;
    let body = match &def.body {
        MacroBody::TemporalCondition(c) => c,
        MacroBody::Cedar(_) => {
            return Err(err(
                format!(
                    "macro `{}` is a cedar macro and cannot be called in a temporal condition position",
                    call.name
                ),
                call.span,
            ));
        }
        MacroBody::TemporalValue(_) => {
            return Err(err(
                format!(
                    "macro `{}` is a value macro (an aggregation or arithmetic over \
                     aggregations); it must appear as a comparison operand \
                     (e.g. `{}(…) <= n`), not as a standalone condition",
                    call.name, call.name
                ),
                call.span,
            ));
        }
    };
    check_arity(def, call.args.len(), call.span)?;
    expand_temporal_call_args(&mut call.args, registry, call.span)?;
    registry.charge_body(def, call.span)?;
    let substituted = substitute_temporal_condition(body.clone(), def, registry, &call)?;
    Ok(substituted)
}

/// Expand the macro-call arguments in place before substitution.
///
/// Call-site arguments are not a macro body, so — unlike a body — they may
/// contain macro calls. The parser tags a bare macro-call argument as
/// `CallArg::Condition` (the grammar tries `condition` before `term`, and a
/// `call` is a valid condition atom). That tagging is correct for a
/// condition-producing macro, but an *aggregation*-producing macro call is
/// really a value term (an aggregate is a `Term`, legal as a comparison
/// operand). So here we split by the callee's kind:
///
///   * an aggregation-macro-call argument is expanded to its `AggExpr` and
///     **re-tagged** as `CallArg::Term(Term::Agg(...))`, so it can fill a
///     term-position parameter (e.g. the `?A` in `bind(?n, ?A, ?B)`'s
///     `?A == ?n`). The comparison-operand-only rule is then checked
///     downstream, exactly as for a raw inline aggregate.
///   * any other condition argument (including a condition-macro call) is
///     expanded as a condition, unchanged from before;
///   * a term argument (e.g. the parenthesized arithmetic `(net(1h) - 1)`)
///     may carry value-macro calls at its leaves — expanded in place via
///     the operand walker, exactly as in a raw comparison operand.
fn expand_temporal_call_args(
    args: &mut [CallArg],
    registry: &mut Registry<'_>,
    call_span: Span,
) -> Result<(), RawMacroError> {
    for arg in args.iter_mut() {
        let c = match arg {
            CallArg::Condition(c) => c,
            CallArg::Term(t) => {
                expand_temporal_operand(t, registry, call_span)?;
                continue;
            }
            CallArg::Within(_) => continue,
        };
        // Is this argument a bare call to an aggregation macro? If so it is
        // a value, not a condition — expand it as an aggregate and re-tag.
        if let ConditionKind::Call(inner) = &c.kind
            && matches!(
                registry.get(&inner.name).map(|d| &d.body),
                Some(MacroBody::TemporalValue(_))
            )
        {
            let ConditionKind::Call(inner) = std::mem::replace(
                &mut c.kind,
                ConditionKind::Tp {
                    var: BinderSlot::Name(String::new()),
                },
            ) else {
                unreachable!("just matched ConditionKind::Call")
            };
            *arg = CallArg::Term(expand_temporal_call_to_value(inner, registry)?);
            continue;
        }
        // An ordinary condition argument (or a condition-macro call).
        expand_temporal_condition(c, registry)?;
    }
    Ok(())
}

fn expand_temporal_call_to_value(
    mut call: Call,
    registry: &mut Registry<'_>,
) -> Result<Term, RawMacroError> {
    let def = registry.get(&call.name).ok_or_else(|| {
        err(
            format!("unknown macro `{}` (no declared `def temporal`)", call.name),
            call.span,
        )
    })?;
    let body = match &def.body {
        MacroBody::TemporalValue(t) => t,
        MacroBody::Cedar(_) => {
            return Err(err(
                format!(
                    "macro `{}` is a cedar macro and cannot be called in a value position",
                    call.name
                ),
                call.span,
            ));
        }
        MacroBody::TemporalCondition(_) => {
            return Err(err(
                format!(
                    "macro `{}` is a condition macro and cannot be used as a value \
                     (a comparison operand); use it in a condition position instead",
                    call.name
                ),
                call.span,
            ));
        }
    };
    check_arity(def, call.args.len(), call.span)?;
    expand_temporal_call_args(&mut call.args, registry, call.span)?;
    registry.charge_body(def, call.span)?;
    let substituted = substitute_temporal_value(body.clone(), def, registry, &call)?;
    Ok(substituted)
}

// ─── Temporal substitution ──────────────────────────────────────────

/// Build the substitution maps for a macro call:
///   * `param_to_arg`: maps `?p` name → call-site argument.
///   * `binder_gensym`: maps `$t` name → freshly-minted concrete name
///     (`<name>$<call-span-start>`).
///
/// Single-identifier checking for binder-position params happens
/// inline at the substitution site (`subst_binder_slot`) rather than
/// being pre-tagged on the registry — the position is known
/// syntactically at substitution time, so the check is local.
///   * `arg_nodes`: maps `?p` name → the argument's node count, charged to
///     `budget` at each paste before the argument is copied.
struct SubstMaps<'a> {
    param_to_arg: BTreeMap<&'a str, &'a CallArg>,
    arg_nodes: BTreeMap<&'a str, usize>,
    binder_gensym: BTreeMap<String, String>,
    call_span: Span,
    macro_name: &'a str,
    budget: &'a mut NodeBudget,
}

impl<'a> SubstMaps<'a> {
    fn build(def: &'a MacroDef, call: &'a Call, budget: &'a mut NodeBudget) -> Self {
        let param_to_arg: BTreeMap<&str, &CallArg> = def
            .params
            .iter()
            .zip(call.args.iter())
            .map(|(p, a)| (p.name.as_str(), a))
            .collect();
        let arg_nodes = param_to_arg
            .iter()
            .map(|(&name, &arg)| (name, call_arg_size(arg)))
            .collect();
        SubstMaps {
            param_to_arg,
            arg_nodes,
            binder_gensym: BTreeMap::new(),
            call_span: call.span,
            macro_name: def.name.as_str(),
            budget,
        }
    }

    /// Charge one paste of `?param_name`'s argument, before it is copied.
    fn charge_paste(&mut self, param_name: &str) -> Result<(), RawMacroError> {
        let nodes = self.arg_nodes.get(param_name).copied().unwrap_or(0);
        charge(self.budget, nodes, self.call_span)
    }

    /// Gensym (memoized) the concrete name to substitute for `$t`.
    fn gensym_for(&mut self, binder_name: &str) -> String {
        if let Some(s) = self.binder_gensym.get(binder_name) {
            return s.clone();
        }
        let s = format!("{}${}", binder_name, self.call_span.start);
        self.binder_gensym
            .insert(binder_name.to_string(), s.clone());
        s
    }

    /// Lookup the call-site argument for `?p`, returning an error if
    /// it's not declared.
    fn arg_for(&self, param_name: &str) -> Result<&'a CallArg, RawMacroError> {
        self.param_to_arg.get(param_name).copied().ok_or_else(|| {
            err(
                format!(
                    "unbound macro parameter `?{param_name}` in body of `{}`",
                    self.macro_name
                ),
                self.call_span,
            )
        })
    }
}

fn substitute_temporal_condition(
    mut body: Condition,
    def: &MacroDef,
    registry: &mut Registry<'_>,
    call: &Call,
) -> Result<Condition, RawMacroError> {
    let mut maps = SubstMaps::build(def, call, &mut registry.budget);
    subst_temporal_condition(&mut body, &mut maps)?;
    Ok(body)
}

fn substitute_temporal_value(
    mut body: Term,
    def: &MacroDef,
    registry: &mut Registry<'_>,
    call: &Call,
) -> Result<Term, RawMacroError> {
    let mut maps = SubstMaps::build(def, call, &mut registry.budget);
    subst_temporal_term(&mut body, &mut maps)?;
    Ok(body)
}

fn subst_temporal_condition(
    c: &mut Condition,
    maps: &mut SubstMaps<'_>,
) -> Result<(), RawMacroError> {
    // Replace a whole-condition sigil reference first.
    if let ConditionKind::SigilRef { sigil, name } = &c.kind {
        match sigil {
            Sigil::Param => {
                // Splice the call-site argument's condition AST here.
                let arg = maps.arg_for(name)?;
                match arg {
                    CallArg::Condition(arg_c) => {
                        maps.charge_paste(name)?;
                        *c = arg_c.clone();
                        return Ok(());
                    }
                    _ => {
                        return Err(err(
                            format!(
                                "macro `{}` parameter `?{name}` is used in a condition position, \
                                 so the call-site argument must be a temporal condition (got a different shape)",
                                maps.macro_name
                            ),
                            maps.call_span,
                        ));
                    }
                }
            }
            Sigil::Binder => {
                // A whole-condition `$t` is unusual but harmless: it
                // means "the condition is just this gensym name" — but
                // a name isn't a condition. Reject.
                return Err(err(
                    format!("macro binder `${name}` used as a whole condition has no meaning"),
                    maps.call_span,
                ));
            }
        }
    }

    match &mut c.kind {
        ConditionKind::And { left, right } => {
            subst_temporal_condition(left, maps)?;
            subst_temporal_condition(right, maps)
        }
        // Internal-only (pin-relativization); never present in a macro
        // body, but recurse defensively.
        ConditionKind::Or { left, right } => {
            subst_temporal_condition(left, maps)?;
            subst_temporal_condition(right, maps)
        }
        ConditionKind::Not { inner } => subst_temporal_condition(inner, maps),
        ConditionKind::Formerly { within, body } => {
            subst_within(within, maps)?;
            subst_temporal_condition(body, maps)
        }
        ConditionKind::Previous { within, body } => {
            subst_within(within, maps)?;
            subst_temporal_condition(body, maps)
        }
        ConditionKind::Since {
            left,
            within,
            right,
            ..
        } => {
            subst_within(within, maps)?;
            subst_temporal_condition(left, maps)?;
            subst_temporal_condition(right, maps)
        }
        ConditionKind::Predicate(p) => {
            for arg in &mut p.args {
                subst_temporal_term(&mut arg.value, maps)?;
            }
            Ok(())
        }
        ConditionKind::Comparison { left, right, .. } => {
            subst_temporal_term(left, maps)?;
            subst_temporal_term(right, maps)
        }
        ConditionKind::Tp { var } => subst_binder_slot(var, maps),
        ConditionKind::Exists { var, body } => {
            subst_binder_slot(&mut var.slot, maps)?;
            subst_temporal_condition(body, maps)
        }
        // A field-injection refinement `?s{ f: v }` (or a nested one) in a
        // macro body: substitute the base first (a `?s` base resolves to a
        // concrete predicate via the early SigilRef branch on re-entry) and
        // resolve any `?p` in the injected values, then conjoin the fields
        // onto the resolved predicate.
        ConditionKind::Refine { base, fields, .. } => {
            subst_temporal_condition(base, maps)?;
            for arg in fields.iter_mut() {
                subst_temporal_term(&mut arg.value, maps)?;
            }
            let (base, fields, _) = take_refine(c).expect("c is a Refine");
            *c = fold_refine(base, fields, maps.call_span)?;
            Ok(())
        }
        // Already handled via the early SigilRef branch above; should
        // never reach here.
        ConditionKind::SigilRef { .. } => unreachable!(),
        // The no-macro-in-macro check rejects this before substitution.
        ConditionKind::Call(_) => unreachable!("macro-in-macro should have been rejected"),
    }
}

fn subst_temporal_agg(a: &mut AggExpr, maps: &mut SubstMaps<'_>) -> Result<(), RawMacroError> {
    match &mut a.kind {
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            subst_binder_slot(bound_var, maps)?;
            for v in for_vars.iter_mut() {
                subst_binder_slot(&mut v.slot, maps)?;
            }
            subst_temporal_condition(body, maps)
        }
        AggExprKind::Count { for_vars, body } => {
            for v in for_vars.iter_mut() {
                subst_binder_slot(&mut v.slot, maps)?;
            }
            subst_temporal_condition(body, maps)
        }
        AggExprKind::Call(_) => unreachable!("macro-in-macro should have been rejected"),
    }
}

/// Substitute a `WithinSpec`: a `ParamRef("w")` resolves to the
/// call-site argument's `Interval`. The argument must be a `within`
/// clause (parsed as `CallArg::Within`); other shapes are kind
/// mismatches.
fn subst_within(w: &mut WithinSpec, maps: &mut SubstMaps<'_>) -> Result<(), RawMacroError> {
    let name = match w {
        WithinSpec::Concrete(_) => return Ok(()),
        WithinSpec::ParamRef(name) => name.clone(),
    };
    let arg = maps.arg_for(&name)?;
    match arg {
        CallArg::Within(interval) => {
            *w = WithinSpec::Concrete(*interval);
            Ok(())
        }
        _ => Err(err(
            format!(
                "macro `{}` parameter `?{name}` is used in a `within` position; \
                 the call-site argument must be an interval literal `<n><unit>` (e.g. `1h`)",
                maps.macro_name
            ),
            maps.call_span,
        )),
    }
}

fn subst_temporal_term(t: &mut Term, maps: &mut SubstMaps<'_>) -> Result<(), RawMacroError> {
    match t {
        Term::ParamRef(name) => {
            let arg = maps.arg_for(name)?;
            match arg {
                // A term-position `?p` argument: any `Term` (including
                // a literal, a Var, a wildcard) splices in directly.
                CallArg::Term(arg_t) => {
                    maps.charge_paste(name)?;
                    *t = arg_t.clone();
                    Ok(())
                }
                // A condition-position arg in a term slot is a kind
                // mismatch.
                CallArg::Condition(_) | CallArg::Within(_) => Err(err(
                    format!(
                        "macro `{}` parameter `?{name}` used in a term position; \
                         the call-site argument has the wrong shape",
                        maps.macro_name
                    ),
                    maps.call_span,
                )),
            }
        }
        Term::BinderRef(name) => {
            let g = maps.gensym_for(name);
            *t = Term::Var(g);
            Ok(())
        }
        Term::Array(items) => {
            for it in items.iter_mut() {
                subst_temporal_term(it, maps)?;
            }
            Ok(())
        }
        // An aggregate term in a macro body (`(sum ?a for … where …) == ?n`):
        // substitute inside it like an aggregation body.
        Term::Agg(agg) => subst_temporal_agg(agg, maps),
        Term::Arith { left, right, .. } => {
            subst_temporal_term(left, maps)?;
            subst_temporal_term(right, maps)
        }
        _ => Ok(()),
    }
}

fn subst_binder_slot(s: &mut BinderSlot, maps: &mut SubstMaps<'_>) -> Result<(), RawMacroError> {
    match s {
        BinderSlot::Name(_) => Ok(()),
        BinderSlot::ParamRef(name) => {
            // Find the parameter index so we can use the binder-pos
            // single-identifier check.
            // The arg must be a CallArg::Term(Term::Var(name)).
            let arg = maps.arg_for(name)?;
            match arg {
                CallArg::Term(Term::Var(ident)) => {
                    *s = BinderSlot::Name(ident.clone());
                    Ok(())
                }
                _ => Err(err(
                    format!(
                        "macro `{}` parameter `?{name}` is used in a binder position, \
                         so the call-site argument must be a single identifier",
                        maps.macro_name
                    ),
                    maps.call_span,
                )),
            }
        }
        BinderSlot::BinderRef(name) => {
            let g = maps.gensym_for(name);
            *s = BinderSlot::Name(g);
            Ok(())
        }
    }
}

// Currently unused: kept to keep the trait-bound on `tast` from being
// trimmed by the "unused imports" warning. Replace this with a real use
// when providers grow macro support.
#[allow(dead_code)]
fn _silence_unused_imports() {
    let _: Option<&tast::Predicate> = None;
    let _: Option<&MacroParam> = None;
}

#[cfg(test)]
mod tests {
    //! Macro expansion tests. We parse a source string through the same
    //! pipeline used by the public `parse` API (parser + expander), then
    //! poke at the resulting AST to assert the macro nodes are gone and
    //! the substitution shapes match expectations.

    use super::*;
    use crate::ast::{ExprKind, PolicySet};
    use crate::parser::parse_policies;

    fn parse_and_expand(src: &str) -> Result<PolicySet, RawMacroError> {
        let mut ps = parse_policies(src).expect("parse should succeed");
        expand(&mut ps, &ParseOptions::default())?;
        Ok(ps)
    }

    fn must_expand(src: &str) -> PolicySet {
        parse_and_expand(src).unwrap_or_else(|e| panic!("expansion failed: {e}"))
    }

    fn must_fail(src: &str) -> RawMacroError {
        parse_and_expand(src)
            .err()
            .unwrap_or_else(|| panic!("expansion unexpectedly succeeded"))
    }

    // ─── Reserved names are never macro calls ────────────────────────

    /// The temporal grammar's `reserved_call_name` rule, which keeps a
    /// reserved name followed by `(` from parsing as a macro call, lists
    /// exactly the names that cannot be defined as macros.
    #[test]
    fn reserved_call_names_match_reserved_macro_names() {
        const GRAMMAR: &str = include_str!("../extension/temporal/grammar.pest");
        let start = GRAMMAR
            .find("reserved_call_name = @{")
            .expect("the grammar defines `reserved_call_name`");
        let rule = &GRAMMAR[start..];
        let rule = &rule[..rule.find("~ !ident_char").expect("the rule ends in a word boundary")];
        let in_grammar: std::collections::BTreeSet<&str> =
            rule.split('"').skip(1).step_by(2).collect();
        let reserved: std::collections::BTreeSet<&str> =
            RESERVED_MACRO_NAMES.iter().copied().collect();
        assert_eq!(
            in_grammar, reserved,
            "`reserved_call_name` in grammar.pest and RESERVED_MACRO_NAMES differ"
        );
    }

    /// No reserved name followed by `(` parses as a macro call, in a
    /// condition, as a call argument, or as a `def temporal` body. The list
    /// test above compares names only; this one checks how the grammar
    /// parses each of them (a name that is a prefix of another, such as
    /// `for` of `formerly`, must not hide the longer one).
    #[test]
    fn no_reserved_name_parses_as_a_macro_call() {
        use crate::extension::temporal::parse::{parse_condition, parse_macro_body};
        for name in RESERVED_MACRO_NAMES {
            let call = format!("name: \"{name}\"");
            for src in [format!("{name}(x)"), format!("m({name}(1))")] {
                if let Ok(c) = parse_condition(&src) {
                    let s = format!("{c:?}");
                    assert!(!s.contains(&call), "`{src}` parsed as a call: {s}");
                }
            }
            let src = format!("{name}(?x)");
            if let Ok(body) = parse_macro_body(&src, dogwood_syntax::DEFAULT_MAX_DEPTH) {
                let s = format!("{body:?}");
                assert!(!s.contains(&call), "body `{src}` parsed as a call: {s}");
            }
        }
    }

    #[test]
    fn tp_only_temporal_macro_expands_to_tp() {
        let ps = must_expand(
            r#"
            def temporal at(?t) { tp(?t) };
            forbid (principal, action == App::Action::"Login", resource)
            when temporal { exists (t: Timepoint). formerly within 5s at(t) };
            "#,
        );
        let s = format!("{:?}", ps.policies[0]);
        assert!(s.contains("Tp {"), "{s}");
        assert!(!s.contains("Call("), "{s}");
    }

    #[test]
    fn decimal_literal_argument_is_substituted() {
        let ps = must_expand(
            r#"
            def temporal paid(?a) { App::Action::"Pay"::request{ input.amt: ?a } };
            forbid (principal, action, resource)
            when temporal { formerly within 5s paid(decimal("1.50")) };
            "#,
        );
        let s = format!("{:?}", ps.policies[0]);
        assert!(s.contains(r#"Decimal("1.50")"#), "{s}");
        assert!(!s.contains("Call("), "{s}");
    }

    // ─── Positive: cedar macros ─────────────────────────────────────

    #[test]
    fn cedar_macro_substitutes_param() {
        let ps = must_expand(
            r#"
                def cedar is_alice(?u) { ?u == User::"alice" };
                permit (principal, action, resource)
                when { is_alice(principal) };
            "#,
        );
        assert_eq!(ps.defs.len(), 0, "defs consumed after expansion");
        // Body should now be `principal == User::"alice"`.
        let body = &ps.policies[0].conditions[0].body;
        match &body.kind {
            ExprKind::BinaryApp { op, left, right } => {
                assert_eq!(*op, crate::ast::BinOp::Eq);
                assert!(
                    matches!(left.kind, ExprKind::Var(_)),
                    "lhs is principal var"
                );
                assert!(matches!(right.kind, ExprKind::Lit(_)), "rhs is entity lit");
            }
            other => panic!("expected BinaryApp after expansion, got {other:?}"),
        }
    }

    #[test]
    fn cedar_macro_used_in_two_policies() {
        let ps = must_expand(
            r#"
                def cedar is_alice(?u) { ?u == User::"alice" };
                permit (principal, action, resource)
                when { is_alice(principal) };
                permit (principal, action, resource)
                when { is_alice(resource) };
            "#,
        );
        assert_eq!(ps.policies.len(), 2);
        for p in &ps.policies {
            let body = &p.conditions[0].body;
            assert!(matches!(body.kind, ExprKind::BinaryApp { .. }), "expanded");
        }
    }

    // ─── Positive: temporal condition macros ────────────────────────

    #[test]
    fn temporal_condition_macro_expands_inline() {
        let ps = must_expand(
            r#"
                def temporal recent_login() {
                    formerly within 1h Drupe::Action::"Login"::request{ user: principal }
                };
                permit (principal, action, resource)
                when temporal { recent_login() };
            "#,
        );
        // The temporal block should now contain a Formerly directly.
        let body = &ps.policies[0].conditions[0].body;
        match &body.kind {
            ExprKind::Extension(crate::extension::Extension::Temporal(t)) => {
                match &t.condition.kind {
                    ConditionKind::Formerly { .. } => {}
                    other => panic!("expected Formerly after expansion, got {other:?}"),
                }
            }
            other => panic!("expected temporal extension, got {other:?}"),
        }
    }

    #[test]
    fn temporal_condition_macro_with_condition_param() {
        // ?s gets substituted; the body uses `?s && something`.
        let ps = must_expand(
            r#"
                def temporal both(?s) {
                    formerly within 1h (?s && Drupe::Action::"Login"::request{})
                };
                permit (principal, action, resource)
                when temporal { both(Drupe::Action::"Logout"::request{}) };
            "#,
        );
        // No leftover Call or SigilRef anywhere.
        let body = &ps.policies[0].conditions[0].body;
        let cond = match &body.kind {
            ExprKind::Extension(crate::extension::Extension::Temporal(t)) => &t.condition,
            other => panic!("expected temporal extension, got {other:?}"),
        };
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
    }

    // ─── Field-injection refinement folding ─────────────────────────

    /// Extract the (single) temporal condition from an expanded policy.
    fn temporal_cond(ps: &PolicySet) -> &Condition {
        match &ps.policies[0].conditions[0].body.kind {
            ExprKind::Extension(crate::extension::Extension::Temporal(t)) => &t.condition,
            other => panic!("expected temporal extension, got {other:?}"),
        }
    }

    /// Find a predicate's arg value rendered as a debug string, for
    /// assertions that a field was (or was not) injected.
    fn pred_of(c: &Condition) -> &crate::extension::temporal::ast::Predicate {
        match &c.kind {
            ConditionKind::Predicate(p) => p,
            other => panic!("expected Predicate, got {other:?}"),
        }
    }

    #[test]
    fn refined_sigil_arg_conjoins_field_onto_predicate() {
        // The core `?s{ field: value }` case: a condition macro refines its
        // predicate-valued argument with an injected field. After
        // expansion the leaf is a plain Predicate whose args include BOTH
        // the caller's inline field and the injected one — proving the
        // fold ran and appended.
        let ps = must_expand(
            r#"
                def temporal approved_recently(?w, ?s) {
                    formerly within ?w (?s{ status: "approved" })
                };
                permit (principal, action, resource)
                when temporal {
                    approved_recently(1h, Drupe::Action::"Transfer"::request{ amount: * })
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
        // formerly within 1h <Predicate>.
        let body = match &cond.kind {
            ConditionKind::Formerly { body, .. } => body,
            other => panic!("expected Formerly, got {other:?}"),
        };
        let p = pred_of(body);
        assert_eq!(p.action, "Transfer");
        // Caller's `amount: a` survives, injected `status: "approved"` is
        // appended — the leaf is a single flat predicate, not a Refine.
        let names: Vec<&str> = p.args.iter().map(|a| a.name.as_str()).collect();
        assert!(names.contains(&"amount"), "caller field kept: {names:?}");
        assert!(
            names.contains(&"status"),
            "injected field present: {names:?}"
        );
        let status = p.args.iter().find(|a| a.name == "status").unwrap();
        assert!(
            matches!(&status.value, Term::String(s) if s == "approved"),
            "injected value is the literal \"approved\", got {:?}",
            status.value
        );
    }

    #[test]
    fn refinement_without_injection_is_identical_to_plain_predicate() {
        // NEGATIVE CONTROL: the SAME macro/policy but WITHOUT the `{ status:
        // … }` refinement must expand to a predicate that does NOT carry a
        // `status` arg. This proves the `status` in the positive test comes
        // from the injection, not from some coincidental path.
        let ps = must_expand(
            r#"
                def temporal approved_recently(?w, ?s) {
                    formerly within ?w (?s)
                };
                permit (principal, action, resource)
                when temporal {
                    approved_recently(1h, Drupe::Action::"Transfer"::request{ amount: * })
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        let body = match &cond.kind {
            ConditionKind::Formerly { body, .. } => body,
            other => panic!("expected Formerly, got {other:?}"),
        };
        let p = pred_of(body);
        let names: Vec<&str> = p.args.iter().map(|a| a.name.as_str()).collect();
        assert!(names.contains(&"amount"), "caller field kept: {names:?}");
        assert!(
            !names.contains(&"status"),
            "no injection means no `status` arg, got {names:?}"
        );
    }

    #[test]
    fn direct_write_refinement_folds_without_a_macro() {
        // D5: the refinement operator works on a directly-written predicate
        // too, no macro involved. `P{a}{b}` folds to a single Predicate.
        let ps = must_expand(
            r#"
                permit (principal, action, resource)
                when temporal {
                    formerly within 1h Drupe::Action::"Transfer"::request{ amount: * }{ status: "approved" }
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
        let body = match &cond.kind {
            ConditionKind::Formerly { body, .. } => body,
            other => panic!("expected Formerly, got {other:?}"),
        };
        let p = pred_of(body);
        let names: Vec<&str> = p.args.iter().map(|a| a.name.as_str()).collect();
        assert!(
            names.contains(&"amount") && names.contains(&"status"),
            "both fields folded onto one predicate: {names:?}"
        );
    }

    #[test]
    fn chained_direct_write_blocks_all_fold() {
        // `P{}{a}{b}` — two chained blocks fold onto one predicate.
        let ps = must_expand(
            r#"
                permit (principal, action, resource)
                when temporal {
                    Drupe::Action::"Transfer"::request{}{ status: "approved" }{ region: "us" }
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
        let p = pred_of(cond);
        let names: Vec<&str> = p.args.iter().map(|a| a.name.as_str()).collect();
        assert!(
            names.contains(&"status") && names.contains(&"region"),
            "both chained blocks folded: {names:?}"
        );
    }

    #[test]
    fn refining_a_non_predicate_is_a_static_error() {
        // D2: if the refined base resolves to something that is NOT a
        // single predicate (here, a conjunction passed as `?s`), the fold
        // must fail with a clear error rather than silently doing nothing.
        let e = must_fail(
            r#"
                def temporal refine_it(?s) {
                    ?s{ status: "approved" }
                };
                permit (principal, action, resource)
                when temporal {
                    refine_it(Drupe::Action::"Transfer"::request{} && Drupe::Action::"Write"::request{})
                };
            "#,
        );
        assert!(
            e.message.contains("field-injection") && e.message.contains("predicate"),
            "D2 error should explain the base must be a predicate, got: {e}"
        );
    }

    // ─── Window argument is a bare interval, not a `within` clause ──

    #[test]
    fn window_arg_is_a_bare_interval() {
        // A macro window parameter `?w` (used as `within ?w` in the body)
        // is supplied at the call site as a bare interval `1h` — NOT
        // `within 1h`. The `within` keyword belongs to the operator in the
        // body; the call passes only the interval. After expansion the
        // operator carries the concrete 1h window.
        let ps = must_expand(
            r#"
                def temporal recent(?w, ?s) {
                    formerly within ?w (?s)
                };
                permit (principal, action, resource)
                when temporal {
                    recent(1h, Drupe::Action::"Login"::request{})
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
        match &cond.kind {
            ConditionKind::Formerly { within, .. } => {
                // The `?w` resolved to the concrete 1h interval the call site
                // supplied as a bare `1h`.
                assert_eq!(within.interval().seconds(), 3600, "?w resolved to 1h");
            }
            other => panic!("expected Formerly, got {other:?}"),
        }
    }

    #[test]
    fn within_keyword_as_call_argument_no_longer_parses() {
        // NEGATIVE CONTROL: the old `within 1h` call-argument form is gone.
        // Writing it at a call site must fail — a bare interval is the only
        // accepted window argument now. (`within 1h` is not a valid term or
        // condition either, so the whole parse fails.)
        let src = r#"
            def temporal recent(?w, ?s) {
                formerly within ?w (?s)
            };
            permit (principal, action, resource)
            when temporal {
                recent(within 1h, Drupe::Action::"Login"::request{})
            };
        "#;
        assert!(
            crate::parser::parse_policies(src).is_err(),
            "`within 1h` as a call argument must no longer parse"
        );
    }

    #[test]
    fn refined_field_value_can_be_a_macro_param() {
        // The injected value may itself be a `?p` — it resolves at the
        // same time the fold runs. `?s{ status: ?v }` with `?v` = a
        // string literal.
        let ps = must_expand(
            r#"
                def temporal approved_as(?s, ?v) {
                    ?s{ status: ?v }
                };
                permit (principal, action, resource)
                when temporal {
                    approved_as(Drupe::Action::"Transfer"::request{ amount: * }, "approved")
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
        let p = pred_of(cond);
        let status = p
            .args
            .iter()
            .find(|a| a.name == "status")
            .expect("status injected");
        assert!(
            matches!(&status.value, Term::String(s) if s == "approved"),
            "injected `?v` resolved to \"approved\", got {:?}",
            status.value
        );
    }

    // ─── Positive: temporal aggregation macros ──────────────────────

    #[test]
    fn count_formerly_style_macro_expands() {
        let ps = must_expand(
            r#"
                def temporal count_formerly(?s) {
                    count for ($t: Timepoint). where (formerly within 1h (?s && tp($t)))
                };
                permit (principal, action, resource)
                when temporal {
                    exists (n: Long). ((count_formerly(Drupe::Action::"Login"::request{})) == n && n > 0)
                };
            "#,
        );
        let body = &ps.policies[0].conditions[0].body;
        let cond = match &body.kind {
            ExprKind::Extension(crate::extension::Extension::Temporal(t)) => &t.condition,
            other => panic!("expected temporal extension, got {other:?}"),
        };
        // The aggregate macro expands into a `Count` sitting as a
        // comparison operand inside the `exists`.
        let agg = find_agg_operand(cond).expect("an aggregate operand");
        match &agg.kind {
            AggExprKind::Count { for_vars, .. } => {
                assert_eq!(for_vars.len(), 1);
                // The gensym name should be "t$<call-span>" (not just "t").
                match &for_vars[0].slot {
                    BinderSlot::Name(n) => {
                        assert!(n.starts_with("t$"), "expected gensym name `t$N`, got `{n}`")
                    }
                    other => panic!("expected concrete Name slot, got {other:?}"),
                }
                // The macro's `$t: Timepoint` annotation is carried through.
                assert_eq!(
                    for_vars[0].ty,
                    crate::extension::temporal::ast::Type::Timepoint
                );
            }
            other => panic!("expected Count, got {other:?}"),
        }
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
    }

    #[test]
    fn agg_macro_call_as_macro_argument_expands() {
        // An aggregation-producing macro call (`count_within(...)`) passed
        // as an argument to another macro (`bind`) whose parameter sits in
        // a comparison-operand position. The parser tags the argument as a
        // `CallArg::Condition` (a bare call parses as a condition atom), and
        // `expand_temporal_call_args` must re-tag it as a `Term::Agg` so it
        // fills the `?A == ?n` slot. This is the composition that lets the
        // stdlib `bind` + `count_within` macros nest.
        let ps = must_expand(
            r#"
                def temporal count_within(?w, ?s) {
                    count for ($t: Timepoint). where (formerly within ?w (?s && tp($t)))
                };
                def temporal bind(?n, ?A, ?B) {
                    exists (?n: Long). (?A == ?n && ?B)
                };
                permit (principal, action, resource)
                when temporal {
                    bind(c, count_within(1h, Drupe::Action::"Login"::request{ input.user: _ }), c > 2)
                };
            "#,
        );
        let body = &ps.policies[0].conditions[0].body;
        let cond = match &body.kind {
            ExprKind::Extension(crate::extension::Extension::Temporal(t)) => &t.condition,
            other => panic!("expected temporal extension, got {other:?}"),
        };
        // The nested `count_within` call expanded into a `Count` aggregate
        // sitting as the comparison operand inside `bind`'s `exists`.
        let agg = find_agg_operand(cond).expect("an aggregate operand");
        match &agg.kind {
            AggExprKind::Count { for_vars, .. } => {
                assert_eq!(for_vars.len(), 1);
                match &for_vars[0].slot {
                    BinderSlot::Name(n) => {
                        assert!(n.starts_with("t$"), "expected gensym name `t$N`, got `{n}`")
                    }
                    other => panic!("expected concrete Name slot, got {other:?}"),
                }
            }
            other => panic!("expected Count, got {other:?}"),
        }
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
    }

    #[test]
    fn condition_macro_in_aggregation_value_slot_rejected() {
        // The dual of the above: a *condition*-producing macro passed into a
        // term/aggregation-value parameter slot stays a `CallArg::Condition`
        // and must be rejected as a shape mismatch, not silently accepted.
        let e = must_fail(
            r#"
                def temporal recent(?w, ?s) { formerly within ?w ?s };
                def temporal bind(?n, ?A, ?B) {
                    exists (?n: Long). (?A == ?n && ?B)
                };
                permit (principal, action, resource)
                when temporal {
                    bind(n, recent(1h, Drupe::Action::"Login"::request{ input.user: _ }), n > 0)
                };
            "#,
        );
        assert!(
            e.message.contains("?A") && e.message.contains("term position"),
            "expected a term-position shape-mismatch on `?A`, got: {e}"
        );
    }

    #[test]
    fn sum_formerly_style_macro_hygiene_no_capture() {
        // ?a in binder position, $t freshly introduced. Crucially, the
        // user passes `t` as the bound-var arg: it must NOT collide with
        // the macro's `$t` (which becomes `t$<span>`).
        let ps = must_expand(
            r#"
                def temporal sum_formerly(?a) {
                    sum ?a for (?a: Long), ($t: Timepoint). where (formerly within 1h (Drupe::Action::"Transfer"::request{ input.amount: ?a } && tp($t)))
                };
                permit (principal, action, resource)
                when temporal {
                    exists (r: Long). ((sum_formerly(t)) == r && r > 0)
                };
            "#,
        );
        let body = &ps.policies[0].conditions[0].body;
        let cond = match &body.kind {
            ExprKind::Extension(crate::extension::Extension::Temporal(t)) => &t.condition,
            other => panic!("expected temporal extension, got {other:?}"),
        };
        // The aggregate macro expands into a `Sum` operand inside `exists`.
        let agg = find_agg_operand(cond).expect("an aggregate operand");
        match &agg.kind {
            AggExprKind::Sum {
                bound_var,
                for_vars,
                ..
            } => {
                // bound_var is the user's `t`.
                assert_eq!(bound_var.name(), "t");
                assert_eq!(for_vars.len(), 2);
                // First slot is `?a` -> user's `t`.
                assert_eq!(for_vars[0].name(), "t");
                // Second slot is `$t` -> gensym `t$N`, NOT `t`.
                let gensym = for_vars[1].name();
                assert!(
                    gensym.starts_with("t$") && gensym != "t",
                    "expected gensym `t$N` distinct from user's `t`, got `{gensym}`"
                );
            }
            other => panic!("expected Sum, got {other:?}"),
        }
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
    }

    #[test]
    fn let_style_macro_binds_result_name_in_binder_and_term_positions() {
        // `let_(?n, ?A, ?B)` = `exists (?n: Long). (?A == ?n && ?B)`. The
        // result param `?n` is used in BOTH the `exists` binder position and
        // a comparison term position; the aggregate `?A` is passed as an
        // ordinary term. Post-expansion the `exists` binder is the caller's
        // `n` and the `?A` aggregate has been spliced into the operand.
        let ps = must_expand(
            r#"
                def temporal let_(?n, ?A, ?B) {
                    exists (?n: Long). (?A == ?n && ?B)
                };
                permit (principal, action, resource)
                when temporal {
                    let_(n, count for (t: Timepoint). where (Drupe::Action::"Login"::request{} && tp(t)), n > 0)
                };
            "#,
        );
        let body = &ps.policies[0].conditions[0].body;
        let cond = match &body.kind {
            ExprKind::Extension(crate::extension::Extension::Temporal(t)) => &t.condition,
            other => panic!("expected temporal extension, got {other:?}"),
        };
        // Top level is the `exists` with binder `n: Long`.
        match &cond.kind {
            ConditionKind::Exists { var, .. } => {
                assert!(matches!(&var.slot, BinderSlot::Name(n) if n == "n"));
                assert_eq!(var.ty, tast::Type::Named(vec!["Long".to_string()]));
            }
            other => panic!("expected Exists, got {other:?}"),
        }
        // The `?A` aggregate was spliced in as a Count operand.
        let agg = find_agg_operand(cond).expect("an aggregate operand");
        assert!(matches!(agg.kind, AggExprKind::Count { .. }), "?A -> Count");
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
    }

    /// Find the first aggregate comparison-operand anywhere in a condition
    /// (test helper for the aggregate-macro expansion tests).
    fn find_agg_operand(c: &Condition) -> Option<&AggExpr> {
        fn agg_of(t: &Term) -> Option<&AggExpr> {
            match t {
                Term::Agg(a) => Some(a.as_ref()),
                _ => None,
            }
        }
        match &c.kind {
            ConditionKind::Comparison { left, right, .. } => agg_of(left).or_else(|| agg_of(right)),
            ConditionKind::And { left, right } | ConditionKind::Since { left, right, .. } => {
                find_agg_operand(left).or_else(|| find_agg_operand(right))
            }
            ConditionKind::Not { inner }
            | ConditionKind::Formerly { body: inner, .. }
            | ConditionKind::Previous { body: inner, .. }
            | ConditionKind::Exists { body: inner, .. } => find_agg_operand(inner),
            _ => None,
        }
    }

    // ─── Negative: errors ───────────────────────────────────────────

    #[test]
    fn unknown_macro_call_in_cedar_is_rejected() {
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when { not_a_macro(principal) };
            "#,
        );
        assert!(e.message.contains("unknown function or macro"), "{e}");
        assert!(e.message.contains("not_a_macro"), "{e}");
    }

    #[test]
    fn arity_mismatch_is_rejected() {
        let e = must_fail(
            r#"
                def cedar foo(?a, ?b) { ?a == ?b };
                permit (principal, action, resource)
                when { foo(principal) };
            "#,
        );
        assert!(e.message.contains("expects 2 argument"), "{e}");
    }

    #[test]
    fn duplicate_macro_name_is_rejected() {
        let e = must_fail(
            r#"
                def cedar foo(?a) { ?a };
                def cedar foo(?b) { ?b };
            "#,
        );
        assert!(e.message.contains("duplicate macro definition"), "{e}");
    }

    #[test]
    fn cedar_macro_called_in_temporal_position_rejected() {
        let e = must_fail(
            r#"
                def cedar c(?p) { ?p == User::"alice" };
                permit (principal, action, resource)
                when temporal { c(principal) };
            "#,
        );
        // The cedar macro can't satisfy a temporal-condition slot.
        assert!(
            e.message.contains("cedar macro") && e.message.contains("temporal"),
            "expected kind-mismatch error mentioning cedar/temporal, got: {e}"
        );
    }

    #[test]
    fn temporal_condition_macro_in_agg_position_rejected() {
        let e = must_fail(
            r#"
                def temporal cond(?p) { Drupe::Action::"Login"::request{} };
                permit (principal, action, resource)
                when temporal {
                    exists (r: Long). ((cond(principal)) == r && r > 0)
                };
            "#,
        );
        assert!(
            e.message.contains("condition macro"),
            "expected condition-vs-agg error, got: {e}"
        );
    }

    #[test]
    fn macro_in_macro_rejected() {
        let e = must_fail(
            r#"
                def cedar inner(?x) { ?x };
                def cedar outer(?y) { inner(?y) };
                permit (principal, action, resource)
                when { outer(principal) };
            "#,
        );
        assert!(e.message.contains("macro-in-macro"), "{e}");
    }

    #[test]
    fn unknown_param_ref_in_body_rejected() {
        let e = must_fail(
            r#"
                def cedar foo(?a) { ?b };
            "#,
        );
        assert!(
            e.message.contains("does not name a declared parameter"),
            "{e}"
        );
    }

    #[test]
    fn temporal_block_in_cedar_macro_body_rejected() {
        // A cedar macro body cannot contain a `temporal { … }` block —
        // even a fully self-contained one — because cedar substitution
        // doesn't descend into the temporal sub-language AST. The
        // well-formedness pass rejects this with a clear message
        // pointing at the offending block.
        let e = must_fail(
            r#"
                def cedar recent_login() {
                    temporal { formerly within 1h Drupe::Action::"Login"::request{} }
                };
                permit (principal, action, resource)
                when { recent_login() };
            "#,
        );
        assert!(
            e.message.contains("`temporal { … }` block is not allowed"),
            "{e}"
        );
    }

    #[test]
    fn provider_invocation_in_cedar_macro_body_rejected() {
        // A provider invocation is an ordinary Cedar call (`Ns::Fn(args)…`),
        // so writing one inside a `def cedar` body is macro-in-macro, which is
        // not supported. (There is no `guardrails { … }` expression form to
        // reject: `guardrails` is a clause tag, transparent sugar for a bare
        // clause, and never appears in an expression position.)
        let e = must_fail(
            r#"
                def cedar flagged() {
                    Pii::Detect("x").severity > decimal("0.5")
                };
                permit (principal, action, resource)
                when { flagged() };
            "#,
        );
        assert!(e.message.contains("macro-in-macro is not supported"), "{e}");
    }

    #[test]
    fn binder_pos_arg_must_be_identifier() {
        // `sum ?a for (?a: Long), ($t: Timepoint).` — ?a is in binder
        // position; calling with a non-identifier should be rejected.
        let e = must_fail(
            r#"
                def temporal sum_lit(?a) {
                    sum ?a for (?a: Long), ($t: Timepoint). where tp($t)
                };
                permit (principal, action, resource)
                when temporal {
                    exists (r: Long). ((sum_lit(42)) == r && r > 0)
                };
            "#,
        );
        assert!(
            e.message.contains("binder position") && e.message.contains("single identifier"),
            "{e}"
        );
    }

    #[test]
    fn stray_param_ref_outside_body_rejected() {
        // Without any def_decl, a bare `?u` should be rejected (it's
        // not a Cedar template slot like `?principal`/`?resource`).
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when { ?u == principal };
            "#,
        );
        assert!(e.message.contains("stray macro parameter"), "{e}");
    }

    #[test]
    fn reserved_macro_name_rejected() {
        let e = must_fail(
            r#"
                def cedar count(?a) { ?a };
            "#,
        );
        assert!(e.message.contains("reserved"), "{e}");
    }

    #[test]
    fn stray_binder_ref_outside_body_rejected() {
        // The binder counterpart of `stray_param_ref_outside_body_rejected`:
        // a `$t` fresh-binder sigil used in a `for`-binder position at the
        // top level (no enclosing macro def) is rejected by the expansion
        // pass, and the message uses the new `$` spelling — not `!`.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    exists (n: Long). ((count for ($t: Timepoint). where (Drupe::Action::"Login"::request{} && tp($t))) == n && n > 0)
                };
            "#,
        );
        assert!(
            e.message.contains("stray macro binder reference `$t`"),
            "expected `$`-spelled stray-binder message, got: {e}"
        );
    }

    // ─── tests for stray sigils in predicate-argument, tp, and exists binder positions

    #[test]
    fn temporal_with_tp_param_ref_rejected() {
        // A temporal condition `tp(?t)` should be rejected by expansion. We
        // assert only that expansion fails (via `must_fail`, which panics on
        // unexpected success), not the specific error message text.
        let e = must_fail(
            r#"
                permit (
                    principal,
                    action == Drupe::Action::"Login",
                    resource
                )
                when temporal {
                    tp(?t)
                };
            "#,
        );
        assert!(!e.message.is_empty(), "rejection must carry a diagnostic");
    }

    #[test]
    fn stray_param_ref_in_predicate_arg_rejected() {
        // Stray macro parameter reference `?x` in a predicate argument must be rejected by expansion.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    formerly within 1h Drupe::Action::"Login"::request{ user: ?x }
                };
            "#,
        );
        assert!(
            e.message.contains("stray macro parameter reference `?x`")
                && e.message.contains("predicate-argument position"),
            "expected predicate-argument stray-param message, got: {e}"
        );
    }

    #[test]
    fn stray_binder_ref_in_predicate_arg_rejected() {
        // Stray macro binder reference `$t` in a predicate argument value position
        // must be rejected by expansion.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    formerly within 1h Drupe::Action::"Login"::request{ user: $t }
                };
            "#,
        );
        assert!(
            e.message.contains("stray macro binder reference `$t`")
                && e.message.contains("predicate-argument position"),
            "expected predicate-argument stray-binder message, got: {e}"
        );
    }

    #[test]
    fn stray_param_ref_nested_in_array_predicate_arg_rejected() {
        // The `check_concrete_term` recursion into `Term::Array`: a sigil
        // nested inside an array literal `[ ?x ]` in a predicate-argument
        // position must still be caught, not just a top-level sigil.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    formerly within 1h Drupe::Action::"Login"::request{ roles: [ ?x ] }
                };
            "#,
        );
        assert!(
            e.message.contains("stray macro parameter reference `?x`")
                && e.message.contains("predicate-argument position"),
            "expected array-nested predicate-argument stray-param message, got: {e}"
        );
    }

    #[test]
    fn stray_param_ref_in_tp_binder_rejected() {
        // Stray macro parameter reference in a timepoint binder `tp(?t)` must be rejected by expansion.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    formerly within 1h (Drupe::Action::"Login"::request{} && tp(?t))
                };
            "#,
        );
        assert!(
            e.message.contains("stray macro parameter reference `?t`")
                && e.message.contains("binder position"),
            "expected tp-binder stray-param message, got: {e}"
        );
    }

    #[test]
    fn stray_binder_ref_in_tp_binder_rejected() {
        // Stray macro binder reference `tp($t)` must be rejected by expansion.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    formerly within 1h (Drupe::Action::"Login"::request{} && tp($t))
                };
            "#,
        );
        assert!(
            e.message.contains("stray macro binder reference `$t`")
                && e.message.contains("binder position"),
            "expected tp-binder stray-binder message, got: {e}"
        );
    }

    #[test]
    fn concrete_predicate_and_tp_still_expand() {
        // The predicate-argument and `tp(…)` binder
        // positions with fully concrete terms (no sigils) must continue to
        // expand cleanly.
        let ps = must_expand(
            r#"
                permit (principal, action, resource)
                when temporal {
                    exists (t: Timepoint). (Drupe::Action::"Login"::request{ user: principal } && tp(t))
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
    }

    #[test]
    fn stray_param_ref_in_exists_binder_rejected() {
        // An exists binder slot with a stray macro parameter reference
        // must be rejected by expansion.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    exists (?x: Timepoint). tp(?x)
                };
            "#,
        );
        assert!(!e.message.is_empty(), "rejection must carry a diagnostic");
    }

    #[test]
    fn stray_binder_ref_in_exists_binder_rejected() {
        // An exists binder slot with a stray macro binder
        // reference should be rejected by expansion.
        let e = must_fail(
            r#"
                permit (principal, action, resource)
                when temporal {
                    exists ($t: Timepoint). tp($t)
                };
            "#,
        );
        assert!(!e.message.is_empty(), "rejection must carry a diagnostic");
    }

    #[test]
    fn concrete_exists_binder_still_expands() {
        // a concrete (named) binder slot must continue to expand cleanly.
        // This proves the new `check_concrete_slot(&var.slot, …)` guard fires on
        // the stray sigil specifically.
        let ps = must_expand(
            r#"
                permit (principal, action, resource)
                when temporal {
                    exists (t: Timepoint). (Drupe::Action::"Login"::request{ user: principal } && tp(t))
                };
            "#,
        );
        let cond = temporal_cond(&ps);
        assert!(no_macro_residue_in_condition(cond), "no macro residue");
    }

    // ─── Helpers ────────────────────────────────────────────────────

    /// Walk a Condition and return false if any unresolved macro AST
    /// node is found — the production sweep ([`check_no_residue`]), as a
    /// predicate.
    fn no_macro_residue_in_condition(c: &Condition) -> bool {
        check_no_residue(c).is_ok()
    }

    // ─── The residue sweep itself ───────────────────────────────────

    fn cond(kind: ConditionKind) -> Condition {
        Condition {
            kind,
            span: Span::new(0, 0),
        }
    }

    #[test]
    fn residue_sweep_reports_a_surviving_value_call() {
        // An `AggExprKind::Call` buried inside an arithmetic operand —
        // the shape the term-argument expansion gap produced. Built
        // directly: every parse path that could produce it is now
        // expanded, so the sweep is exercised as the backstop it is.
        let call = Call {
            span: Span::new(0, 0),
            name: "net".to_string(),
            args: Vec::new(),
        };
        let agg = AggExpr {
            span: Span::new(0, 0),
            kind: AggExprKind::Call(call),
        };
        let c = cond(ConditionKind::Comparison {
            op: tast::CmpOp::Le,
            left: Term::Arith {
                op: tast::ArithOp::Mul,
                left: Box::new(Term::Integer(2)),
                right: Box::new(Term::Agg(Box::new(agg))),
            },
            right: Term::Integer(5),
        });
        let e = check_no_residue(&c).unwrap_err();
        assert!(
            e.message.contains("unexpanded macro call `net`"),
            "got: {}",
            e.message
        );
    }

    #[test]
    fn residue_sweep_reports_a_surviving_sigil_in_an_array() {
        // A `?p` hiding inside an array element of a predicate argument.
        let c = cond(ConditionKind::Predicate(Predicate {
            span: Span::new(0, 0),
            namespace: vec!["Drupe".to_string(), "Action".to_string()],
            action: "P".to_string(),
            kind: "request".to_string(),
            args: vec![NamedArg {
                name: "f".to_string(),
                value: Term::Array(vec![Term::ParamRef("p".to_string())]),
            }],
        }));
        let e = check_no_residue(&c).unwrap_err();
        assert!(
            e.message.contains("unsubstituted reference `?p`"),
            "got: {}",
            e.message
        );
    }

    #[test]
    fn residue_sweep_reports_a_surviving_within_hole() {
        // A `within ?w` that substitution never filled.
        let c = cond(ConditionKind::Formerly {
            within: WithinSpec::ParamRef("w".to_string()),
            body: Box::new(cond(ConditionKind::Tp {
                var: BinderSlot::Name("t".to_string()),
            })),
        });
        let e = check_no_residue(&c).unwrap_err();
        assert!(
            e.message
                .contains("unsubstituted reference `?w` in a `within` position"),
            "got: {}",
            e.message
        );
    }

    // ─── Post-expansion closedness (the re-check's second half) ─────────

    #[test]
    fn macro_expansion_leaving_a_free_variable_is_rejected() {
        // A macro body carrying a `$leak` it never binds: hygiene renames
        // it to a gensym, which leaves the leaf unclosed after expansion.
        // (A plain `leak` is rejected earlier, by the per-def check.) The
        // parse-time closedness check cannot see it (the leaf is an opaque
        // `Call`), so the POST-EXPANSION re-run must reject it with the
        // wrapped message. (mcagg_0524 pins the range-restriction half of
        // the re-run; this pins the closedness half.)
        let e = must_fail(
            r#"
                def temporal leaky(?w) {
                    formerly within ?w Drupe::Action::"Login"::request{ input.user: $leak }
                };
                permit (principal, action, resource)
                when temporal {
                    leaky(1h)
                };
            "#,
        );
        let msg = e.to_string();
        assert!(
            msg.contains("temporal binding check failed after expansion"),
            "must be the post-expansion re-run: {msg}"
        );
        assert!(
            msg.contains("variable `leak$0` is free in this temporal condition"),
            "must be the closedness rejection: {msg}"
        );
    }

    // ─── Hygiene: no plain identifiers in a `def temporal` body ─────────

    fn assert_plain_ident_rejected(src: &str, name: &str) {
        let e = must_fail(src);
        assert!(
            e.message
                .contains(&format!("plain identifier `{name}` is not allowed")),
            "got: {}",
            e.message
        );
        assert!(
            e.message.contains(&format!("write `${name}`")),
            "must point to the `$` spelling: {}",
            e.message
        );
    }

    #[test]
    fn plain_exists_binder_in_temporal_body_is_rejected() {
        // The capture shape: the plain `u` binder would capture the `u` in
        // the spliced call-site argument, so the forbid would correlate on
        // the macro's `u` instead of the caller's.
        assert_plain_ident_rejected(
            r#"
                def temporal after_login(?c) {
                    exists (u: String). ((formerly within 1h Drupe::Action::"Login"::request{ input.user: u }) && ?c)
                };
                forbid (principal, action, resource)
                when temporal {
                    exists (u: String). (Drupe::Action::"Transfer"::request{ input.user: u }
                        && after_login(formerly within 1h Drupe::Action::"Read"::request{ input.user: u }))
                };
            "#,
            "u",
        );
    }

    #[test]
    fn plain_binder_is_rejected_even_if_no_call_site_shares_its_name() {
        // The check is on the definition, not on a call: a capture-prone
        // def is refused before any caller can trip over it.
        assert_plain_ident_rejected(
            r#"
                def temporal after_login(?c) {
                    exists (v: String). ((formerly within 1h Drupe::Action::"Login"::request{ input.user: v }) && ?c)
                };
                permit (principal, action, resource);
            "#,
            "v",
        );
    }

    #[test]
    fn plain_for_binder_in_aggregate_body_is_rejected() {
        assert_plain_ident_rejected(
            r#"
                def temporal logins_while(?c) {
                    count for (u: String). where (formerly within 1h (Drupe::Action::"Login"::request{ input.user: u } && ?c))
                };
                permit (principal, action, resource);
            "#,
            "u",
        );
    }

    #[test]
    fn plain_sum_bound_variable_is_rejected() {
        assert_plain_ident_rejected(
            r#"
                def temporal total_within(?w) {
                    sum a for (a: Long), ($t: Timepoint). where (formerly within ?w (Drupe::Action::"Transfer"::request{ input.amount: a } && tp($t)))
                };
                permit (principal, action, resource);
            "#,
            "a",
        );
    }

    #[test]
    fn plain_tp_variable_is_rejected() {
        assert_plain_ident_rejected(
            r#"
                def temporal logins_within(?w) {
                    count for ($t: Timepoint). where (formerly within ?w (Drupe::Action::"Login"::request{} && tp(t)))
                };
                permit (principal, action, resource);
            "#,
            "t",
        );
    }

    #[test]
    fn plain_free_variable_in_temporal_body_is_rejected() {
        // The reverse direction: an unbound plain `u` would silently bind to
        // whatever `u` the call site has in scope (dynamic scoping).
        assert_plain_ident_rejected(
            r#"
                def temporal read_by(?c) {
                    (formerly within 1h Drupe::Action::"Read"::request{ input.user: u }) && ?c
                };
                permit (principal, action, resource);
            "#,
            "u",
        );
    }

    #[test]
    fn plain_variable_in_value_body_is_rejected() {
        assert_plain_ident_rejected(
            r#"
                def temporal plus_n(?w) {
                    (count for ($t: Timepoint). where (formerly within ?w (Drupe::Action::"Login"::request{} && tp($t)))) + n
                };
                permit (principal, action, resource);
            "#,
            "n",
        );
    }

    #[test]
    fn sigil_binder_does_not_capture_a_same_named_call_site_variable() {
        // The `$u` spelling of the capture shape: the macro's binder is
        // gensym-renamed, so the `u` spliced from the call-site argument
        // stays bound by the caller's `exists (u: String)`.
        let ps = must_expand(
            r#"
                def temporal after_login(?c) {
                    exists ($u: String). ((formerly within 1h Drupe::Action::"Login"::request{ input.user: $u }) && ?c)
                };
                forbid (principal, action, resource)
                when temporal {
                    exists (u: String). (Drupe::Action::"Transfer"::request{ input.user: u }
                        && after_login(formerly within 1h Drupe::Action::"Read"::request{ input.user: u }))
                };
            "#,
        );
        let outer = temporal_cond(&ps);
        let ConditionKind::Exists { var, body } = &outer.kind else {
            panic!("expected the caller's exists, got {outer:?}")
        };
        assert_eq!(var.slot, BinderSlot::Name("u".to_string()));
        // `Transfer{u} && <expansion>`: the expansion is the right conjunct.
        let ConditionKind::And { right, .. } = &body.kind else {
            panic!("expected a conjunction, got {body:?}")
        };
        let ConditionKind::Exists { var: inner, .. } = &right.kind else {
            panic!("expected the macro's exists, got {right:?}")
        };
        match &inner.slot {
            BinderSlot::Name(n) => assert_ne!(n, "u", "the macro binder must be renamed"),
            other => panic!("expected a concrete Name slot, got {other:?}"),
        }
    }
}
