import Dogwood.Frontend.Augment.Batch

/-!
# Inlining action contexts that are common-type references

An action's context may be a reference to a common type (`context: Ctx`). Before the hoisted
fields can be added to the context record, the crate replaces the reference by an inlined copy
of the record it names (`inline_selected_context_references`, `schema_augment.rs`): it
resolves every name of the fragment as Cedar does
(`Fragment::to_internal_name_fragment_with_resolved_types`), follows the reference to its
terminal type, deep-inlines the common-type references nested in it, pins the bare extension
type names to `__cedar::`, and reads the result back as JSON schema (so that the common types
`String` and `Long` become the primitive types).

Cedar's name resolution (`ConditionalName::resolve`): a name written with a namespace is taken
as written; an unqualified name `N` written in the namespace `NS` is `NS::N` if that is defined,
else `N`. A common type is preferred to an entity type of the same name. The builtin types
`Bool`, `Long`, `String` and the extension types are common types in the `__cedar` namespace and,
unless the root namespace defines that name, in the root namespace too.

Cedar's own error messages are not reproduced: an undefined name is reported as `failed to
resolve type: <name>`, and the fragment-level checks Cedar runs before resolution
(`ValidatorSchemaFragment::from_schema_fragment`) and the resolution of action groups are not
modelled. For a schema whose common types refer to each other in a cycle through a record or a
set, the crate's deep inlining finds a reference to a type it is inlining around it, and reports
a cyclic chain; here the recursion is bounded instead, by more than any acyclic inlining needs,
and its exhaustion reports the same message.

The definitions test names against lists and look common types up in lists, which with `n`
actions and common types takes time quadratic in `n`; the last section computes the same with
hash indices, proves it equal, and makes the compiled code run it.
-/

namespace Dogwood.Frontend.Augment

open CedarSchema

/-- Cedar's extension types (`Extensions::all_available().ext_types()`). -/
def extensionTypes : List String := ["datetime", "decimal", "duration", "ipaddr"]

/-- The type names Cedar defines: the primitive types and the extension types. -/
def builtinTypes : List String := ["Bool", "Long", "String"] ++ extensionTypes

/-- The type names a fragment defines (Cedar `AllDefs`, with the builtins), fully qualified. -/
structure Defs where
  common : List String
  entity : List String

/-- The fully qualified names the fragment defines. -/
def Defs.ofFragment (f : Fragment) : Defs :=
  let common := f.flatMap fun (ns, nd) => nd.commonTypes.map fun (id, _) => qualify ns id
  let entity := f.flatMap fun (ns, nd) => nd.entityTypes.map fun (id, _) => qualify ns id
  { common, entity }

/-- `n` is a common type: a user's, `__cedar::<builtin>`, or a builtin's root alias that the
root namespace does not define. -/
def Defs.isCommon (D : Defs) (n : String) : Bool :=
  D.common.contains n || builtinTypes.any (fun b => n == "__cedar::" ++ b) ||
    (builtinTypes.contains n && !D.entity.contains n)

/-- `n` is an entity type. -/
def Defs.isEntity (D : Defs) (n : String) : Bool := D.entity.contains n

/-- What a reference may name. -/
inductive RefKind where
  | common | entity | commonOrEntity
deriving DecidableEq, BEq

/-- The fully qualified name the name `n`, written in the namespace `ns`, resolves to (Cedar
`ConditionalName::resolve`). -/
def Defs.resolveName (D : Defs) (ns : Option String) (kind : RefKind) (n : String) :
    Except String String :=
  let candidates := if isUnqualified n then
      match ns with
      | some m => [m ++ "::" ++ n, n]
      | none => [n]
    else [n]
  match candidates.find? fun p =>
      (kind != .entity && D.isCommon p) || (kind != .common && D.isEntity p) with
  | some p => .ok p
  | none => .error s!"failed to resolve type: {n}"

mutual

/-- The type, written in the namespace `ns`, with every name fully qualified and each
entity-or-common reference resolved to an entity type or a common-type reference (Cedar's
`fully_qualify_type_references`, then `resolve_entity_or_common_type`). -/
def resolveType (D : Defs) (ns : Option String) : SchemaType → Except String SchemaType
  | .commonRef n => return .commonRef (← D.resolveName ns .common n)
  | .entity n => return .entity (← D.resolveName ns .entity n)
  | .entityOrCommon n => do
    let r ← D.resolveName ns .commonOrEntity n
    return if D.isCommon r then .commonRef r else .entity r
  | .set t => return .set (← resolveType D ns t)
  | .record attrs add => return .record (← resolveAttrs D ns attrs) add
  | .string => pure .string
  | .long => pure .long
  | .boolean => pure .boolean
  | .extension n => pure (.extension n)

def resolveAttrs (D : Defs) (ns : Option String) :
    List (String × AttrType) → Except String (List (String × AttrType))
  | [] => pure []
  | (k, ⟨t, req, anns⟩) :: rest => do
    return (k, ⟨← resolveType D ns t, req, anns⟩) :: (← resolveAttrs D ns rest)

end

/-- The fragment's common types, by fully qualified name, with their types resolved; an error
when some name of the fragment does not resolve (common types, entity types and action
`appliesTo`, in Cedar's order: namespaces, then a namespace's common types, entity types and
actions). -/
def resolvedDefs (f : Fragment) : Except String (List (String × SchemaType)) := do
  let D := Defs.ofFragment f
  let perNs ← f.mapM fun (ns, nd) => do
    let commons ← nd.commonTypes.mapM fun (id, ct) => do
      return (qualify ns id, ← resolveType D ns ct.ty)
    for (_, et) in nd.entityTypes do
      match et.kind with
      | .standard memberOf shape tags =>
        for m in memberOf do
          let _ ← D.resolveName ns .entity m
        let _ ← resolveType D ns shape
        if let some t := tags then
          let _ ← resolveType D ns t
      | .enum _ => pure ()
    for (_, a) in nd.actions do
      if let some ap := a.appliesTo then
        for p in ap.principalTypes ++ ap.resourceTypes do
          let _ ← D.resolveName ns .entity p
        let _ ← resolveType D ns ap.context
    return commons
  return perNs.flatten

/-- The name a context names, when it is a type reference (the crate's `context_reference_name`). -/
def contextReferenceName : SchemaType → Option String
  | .commonRef n => some n
  | .entityOrCommon n => some n
  | _ => none

/-- A resolved type read back as JSON schema: `{"type": "String"}` is the primitive `String`,
likewise `Long` and `Boolean`; any other name stays a common-type reference. -/
def readBack : SchemaType → SchemaType
  | .commonRef "String" => .string
  | .commonRef "Long" => .long
  | .commonRef "Boolean" => .boolean
  | t => t

/-- The message of a chain of references that comes back to a type it has visited. -/
def cyclicChain : String := "context type reference chain is cyclic and cannot be resolved"

/-- Follow a chain of common-type references through `defs` to its end; a bare extension type
name at the end is pinned to `__cedar::` (the chase of the crate's `normalize_value`). -/
def chase (defs : List (String × SchemaType)) : Nat → List String → SchemaType →
    Except String SchemaType
  | 0, _, _ => .error cyclicChain
  | fuel + 1, visited, .commonRef n =>
    match defs.lookup n with
    | some d => if visited.contains n then .error cyclicChain else chase defs fuel (n :: visited) d
    | none => .ok (if extensionTypes.contains n then .commonRef ("__cedar::" ++ n) else .commonRef n)
  | _ + 1, _, t => .ok t

mutual

/-- The resolved type with every nested common-type reference that `defs` defines inlined
(the crate's `normalize_resolved_type`), read back as JSON schema. An attribute keeps its
`required` flag and annotations. `fuel` bounds the depth. -/
def normalizeType (defs : List (String × SchemaType)) : Nat → SchemaType → Except String SchemaType
  | 0, _ => .error cyclicChain
  | fuel + 1, t => do
    match ← chase defs (defs.length + 1) [] t with
    | .record attrs add => return .record (← normalizeAttrs defs fuel attrs) add
    | .set e => return .set (← normalizeType defs fuel e)
    | t' => return readBack t'

def normalizeAttrs (defs : List (String × SchemaType)) (fuel : Nat) :
    List (String × AttrType) → Except String (List (String × AttrType))
  | [] => pure []
  | (k, ⟨t, req, anns⟩) :: rest => do
    return (k, ⟨← normalizeType defs fuel t, req, anns⟩) :: (← normalizeAttrs defs fuel rest)

end

mutual

/-- The number of nodes of a type. -/
def typeNodes : SchemaType → Nat
  | .set t => typeNodes t + 1
  | .record attrs _ => attrsNodes attrs + 1
  | _ => 1

def attrsNodes : List (String × AttrType) → Nat
  | [] => 0
  | (_, ⟨t, _, _⟩) :: rest => typeNodes t + attrsNodes rest

end

/-- Follow the context reference chain of the action `id` to its terminal type, through at most
`bound` references (the crate's top-level chase in `inline_selected_context_references`). -/
def chaseContext (defs : List (String × SchemaType)) (id : String) (bound : Nat) :
    Nat → Nat → SchemaType → Except String SchemaType
  | 0, _, t => .ok t
  | fuel + 1, steps, t =>
    match t with
    | .commonRef n =>
      if steps + 1 > bound then
        .error s!"action `{escapedActionId id}` context reference is cyclic and cannot be resolved"
      else match defs.lookup n with
        | some next => chaseContext defs id bound fuel (steps + 1) next
        | none => .ok t
    | _ => .ok t

/-- The inlined context of one action, `none` when it is not a reference once resolved. -/
def inlineContext (D : Defs) (defs : List (String × SchemaType)) (ns : Option String)
    (id : String) (context : SchemaType) : Except String (Option SchemaType) := do
  let resolved ← resolveType D ns context
  match resolved with
  | .commonRef _ =>
    let bound := defs.length + 1
    let terminal ← chaseContext defs id bound (bound + 1) 0 resolved
    let depth := attrsNodes (defs.map fun (k, t) => (k, ⟨t, true, []⟩)) + typeNodes terminal + 1
    match normalizeType defs depth terminal with
    | .ok t => return some t
    | .error m => throw s!"action `{escapedActionId id}`: {m}"
  | _ => return none

/-- The `(namespace, action id)` of every action of the fragment, in the fragment's order. -/
def actionKeys (f : Fragment) : List (Option String × String) :=
  f.flatMap fun (ns, nd) => nd.actions.map fun (id, _) => (ns, id)

/-- Inline the context of the action `id` of the namespace `ns`, when `selected` admits it and
its context is a type reference (one step of the crate's Phase A and Phase B). -/
def inlineStep (D : Defs) (defs : List (String × SchemaType)) (selected : Option String → String → Bool)
    (out : Fragment) (key : Option String × String) : Except String Fragment :=
  let (ns, id) := key
  if selected ns id then
    match actionAt out ns id with
    | some a =>
      match a.appliesTo with
      | some ap =>
        if (contextReferenceName ap.context).isSome then
          match inlineContext D defs ns id ap.context with
          | .ok (some t) => .ok (setAction out ns id { a with appliesTo := some { ap with context := t } })
          | .ok none => .ok out
          | .error e => .error e
        else .ok out
      | none => .ok out
    | none => .ok out
  else .ok out

/-- Some action that `selected` admits has a context that is a type reference. -/
def anyReference (f : Fragment) (selected : Option String → String → Bool) : Bool :=
  f.any fun (ns, nd) => nd.actions.any fun (id, a) =>
    selected ns id && (a.appliesTo.any fun ap => (contextReferenceName ap.context).isSome)

/-- Inline the contexts of the actions `selected` admits that are type references (the crate's
`inline_selected_context_references`). -/
def inlineSelectedContexts (f : Fragment) (selected : Option String → String → Bool) :
    Except String Fragment :=
  if !anyReference f selected then .ok f
  else
    match resolvedDefs f with
    | .error e => .error s!"resolve schema type references: {e}"
    | .ok defs => (actionKeys f).foldlM (inlineStep (Defs.ofFragment f) defs selected) f

/-! ## Inlining with hash indices

`inlineSelectedContexts` tests each name against the lists of `Defs`, looks each common type up
in the list `resolvedDefs` returns, recomputes the number and the total size of the common types
for each action, follows an alias chain with a list of the names it has visited, and folds
`inlineStep`, which finds and replaces each action by list scans of the fragment. With `n`
actions and common types that takes time quadratic in `n`. The definitions below compute the same
from hash sets and maps (`DefsIx`, `TypeDefs`), with each count computed once, and replace the
actions in one pass (`foldlM_batch`). Each is proved equal to its definition above
(`resolveTypeIx_eq`, `chaseIx_eq`, `normalizeTypeIx_eq`, `chaseContextIx_eq`,
`inlineContextIx_eq`, `inlineStep_eq`); `resolvedDefs_eq_impl` and
`inlineSelectedContexts_eq_impl` make the compiled code run them. -/

/-- `Defs`, with the membership tests answered from hash sets (`DefsIx.ofFragment`). -/
structure DefsIx where
  common : List String
  entity : List String
  hasCommon : String → Bool
  hasEntity : String → Bool
  hasCommon_eq : ∀ n, hasCommon n = common.contains n
  hasEntity_eq : ∀ n, hasEntity n = entity.contains n

/-- The lists the tests answer for. -/
def DefsIx.toDefs (D : DefsIx) : Defs := { common := D.common, entity := D.entity }

/-- `Defs.ofFragment`, with the names in hash sets. -/
def DefsIx.ofFragment (f : Fragment) : DefsIx :=
  let D := Defs.ofFragment f
  let commonSet := Std.HashSet.ofList D.common
  let entitySet := Std.HashSet.ofList D.entity
  { common := D.common, entity := D.entity
    hasCommon := commonSet.contains, hasEntity := entitySet.contains
    hasCommon_eq := fun _ => Std.HashSet.contains_ofList
    hasEntity_eq := fun _ => Std.HashSet.contains_ofList }

theorem DefsIx.toDefs_ofFragment (f : Fragment) :
    (DefsIx.ofFragment f).toDefs = Defs.ofFragment f := rfl

/-- `Defs.isCommon`. -/
def DefsIx.isCommon (D : DefsIx) (n : String) : Bool :=
  D.hasCommon n || builtinTypes.any (fun b => n == "__cedar::" ++ b) ||
    (builtinTypes.contains n && !D.hasEntity n)

theorem DefsIx.isCommon_eq (D : DefsIx) (n : String) : D.isCommon n = D.toDefs.isCommon n := by
  simp only [DefsIx.isCommon, Defs.isCommon, DefsIx.toDefs, D.hasCommon_eq, D.hasEntity_eq]

/-- `Defs.isEntity`. -/
def DefsIx.isEntity (D : DefsIx) (n : String) : Bool := D.hasEntity n

theorem DefsIx.isEntity_eq (D : DefsIx) (n : String) : D.isEntity n = D.toDefs.isEntity n :=
  D.hasEntity_eq n

/-- `Defs.resolveName`. -/
def DefsIx.resolveName (D : DefsIx) (ns : Option String) (kind : RefKind) (n : String) :
    Except String String :=
  let candidates := if isUnqualified n then
      match ns with
      | some m => [m ++ "::" ++ n, n]
      | none => [n]
    else [n]
  match candidates.find? fun p =>
      (kind != .entity && D.isCommon p) || (kind != .common && D.isEntity p) with
  | some p => .ok p
  | none => .error s!"failed to resolve type: {n}"

theorem DefsIx.resolveName_eq (D : DefsIx) (ns : Option String) (kind : RefKind) (n : String) :
    D.resolveName ns kind n = D.toDefs.resolveName ns kind n := by
  simp only [DefsIx.resolveName, Defs.resolveName, DefsIx.isCommon_eq, DefsIx.isEntity_eq]

mutual

/-- `resolveType`. -/
def resolveTypeIx (D : DefsIx) (ns : Option String) : SchemaType → Except String SchemaType
  | .commonRef n => return .commonRef (← D.resolveName ns .common n)
  | .entity n => return .entity (← D.resolveName ns .entity n)
  | .entityOrCommon n => do
    let r ← D.resolveName ns .commonOrEntity n
    return if D.isCommon r then .commonRef r else .entity r
  | .set t => return .set (← resolveTypeIx D ns t)
  | .record attrs add => return .record (← resolveAttrsIx D ns attrs) add
  | .string => pure .string
  | .long => pure .long
  | .boolean => pure .boolean
  | .extension n => pure (.extension n)

def resolveAttrsIx (D : DefsIx) (ns : Option String) :
    List (String × AttrType) → Except String (List (String × AttrType))
  | [] => pure []
  | (k, ⟨t, req, anns⟩) :: rest => do
    return (k, ⟨← resolveTypeIx D ns t, req, anns⟩) :: (← resolveAttrsIx D ns rest)

end

mutual

theorem resolveTypeIx_eq (D : DefsIx) (ns : Option String) :
    ∀ t, resolveTypeIx D ns t = resolveType D.toDefs ns t
  | .commonRef n => by simp only [resolveTypeIx, resolveType, DefsIx.resolveName_eq]
  | .entity n => by simp only [resolveTypeIx, resolveType, DefsIx.resolveName_eq]
  | .entityOrCommon n => by
    simp only [resolveTypeIx, resolveType, DefsIx.resolveName_eq, DefsIx.isCommon_eq]
  | .set t => by simp only [resolveTypeIx, resolveType, resolveTypeIx_eq D ns t]
  | .record attrs add => by simp only [resolveTypeIx, resolveType, resolveAttrsIx_eq D ns attrs]
  | .string => rfl
  | .long => rfl
  | .boolean => rfl
  | .extension _ => rfl

theorem resolveAttrsIx_eq (D : DefsIx) (ns : Option String) :
    ∀ attrs, resolveAttrsIx D ns attrs = resolveAttrs D.toDefs ns attrs
  | [] => rfl
  | (k, ⟨t, req, anns⟩) :: rest => by
    simp only [resolveAttrsIx, resolveAttrs, resolveTypeIx_eq D ns t, resolveAttrsIx_eq D ns rest]

end

/-- `resolvedDefs`, with the names in hash sets. -/
def resolvedDefsImpl (f : Fragment) : Except String (List (String × SchemaType)) := do
  let D := DefsIx.ofFragment f
  let perNs ← f.mapM fun (ns, nd) => do
    let commons ← nd.commonTypes.mapM fun (id, ct) => do
      return (qualify ns id, ← resolveTypeIx D ns ct.ty)
    for (_, et) in nd.entityTypes do
      match et.kind with
      | .standard memberOf shape tags =>
        for m in memberOf do
          let _ ← D.resolveName ns .entity m
        let _ ← resolveTypeIx D ns shape
        if let some t := tags then
          let _ ← resolveTypeIx D ns t
      | .enum _ => pure ()
    for (_, a) in nd.actions do
      if let some ap := a.appliesTo then
        for p in ap.principalTypes ++ ap.resourceTypes do
          let _ ← D.resolveName ns .entity p
        let _ ← resolveTypeIx D ns ap.context
    return commons
  return perNs.flatten

@[csimp]
theorem resolvedDefs_eq_impl : @resolvedDefs = @resolvedDefsImpl := by
  funext f
  simp only [resolvedDefs, resolvedDefsImpl, resolveTypeIx_eq, DefsIx.resolveName_eq,
    DefsIx.toDefs_ofFragment]

/-- The resolved common types `list`, with the lookup of a name in them, their number and their
total number of nodes (`TypeDefs.ofList` computes them once, with the types in a hash map). -/
structure TypeDefs where
  list : List (String × SchemaType)
  find : String → Option SchemaType
  size : Nat
  nodes : Nat
  find_eq : ∀ n, find n = list.lookup n
  size_eq : size = list.length
  nodes_eq : nodes = attrsNodes (list.map fun (k, t) => (k, ⟨t, true, []⟩))

/-- The total number of nodes of the types of `l`, summed in a loop rather than by
`attrsNodes`'s recursion, whose depth is the number of types. -/
def totalNodes (l : List (String × SchemaType)) : Nat :=
  l.foldl (fun n p => n + typeNodes p.2) 0

theorem totalNodes_eq (l : List (String × SchemaType)) :
    totalNodes l = attrsNodes (l.map fun (k, t) => (k, ⟨t, true, []⟩)) := by
  suffices h : ∀ acc, l.foldl (fun n p => n + typeNodes p.2) acc =
      acc + attrsNodes (l.map fun (k, t) => (k, ⟨t, true, []⟩)) by
    simpa [totalNodes] using h 0
  induction l with
  | nil => intro acc; simp [attrsNodes]
  | cons p rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, attrsNodes, ih]
    omega

/-- The resolved common types `l`, in a hash map. -/
def TypeDefs.ofList (l : List (String × SchemaType)) : TypeDefs :=
  let m := Index.lookupIndex l
  { list := l
    find := fun n => m[n]?
    size := l.length
    nodes := totalNodes l
    find_eq := fun n => Index.lookupIndex_getElem? l n
    size_eq := rfl
    nodes_eq := totalNodes_eq l }

/-- `chase`, with the common types in `TypeDefs` and the names visited in a hash set. -/
def chaseIx (T : TypeDefs) : Nat → Std.HashSet String → SchemaType → Except String SchemaType
  | 0, _, _ => .error cyclicChain
  | fuel + 1, visited, .commonRef n =>
    match T.find n with
    | some d =>
      if visited.contains n then .error cyclicChain else chaseIx T fuel (visited.insert n) d
    | none =>
      .ok (if extensionTypes.contains n then .commonRef ("__cedar::" ++ n) else .commonRef n)
  | _ + 1, _, t => .ok t

theorem chaseIx_eq (T : TypeDefs) :
    ∀ (fuel : Nat) (s : Std.HashSet String) (l : List String),
      (∀ x, s.contains x = l.contains x) → ∀ t, chaseIx T fuel s t = chase T.list fuel l t
  | 0, _, _, _, _ => rfl
  | fuel + 1, s, l, h, t => by
    cases t with
    | commonRef n =>
      simp only [chaseIx, chase, h n, T.find_eq n]
      cases T.list.lookup n with
      | none => rfl
      | some d =>
        simp only
        split
        · rfl
        · refine chaseIx_eq T fuel _ _ (fun x => ?_) d
          rw [Std.HashSet.contains_insert, List.contains_cons, h x]
          by_cases hx : x = n
          · subst hx; simp
          · rw [beq_false_of_ne hx, beq_false_of_ne (Ne.symm hx)]
    | _ => rfl

mutual

/-- `normalizeType`. -/
def normalizeTypeIx (T : TypeDefs) : Nat → SchemaType → Except String SchemaType
  | 0, _ => .error cyclicChain
  | fuel + 1, t => do
    match ← chaseIx T (T.size + 1) ∅ t with
    | .record attrs add => return .record (← normalizeAttrsIx T fuel attrs) add
    | .set e => return .set (← normalizeTypeIx T fuel e)
    | t' => return readBack t'

def normalizeAttrsIx (T : TypeDefs) (fuel : Nat) :
    List (String × AttrType) → Except String (List (String × AttrType))
  | [] => pure []
  | (k, ⟨t, req, anns⟩) :: rest => do
    return (k, ⟨← normalizeTypeIx T fuel t, req, anns⟩) :: (← normalizeAttrsIx T fuel rest)

end

theorem normalizeIx_eq (T : TypeDefs) : ∀ fuel,
    (∀ t, normalizeTypeIx T fuel t = normalizeType T.list fuel t) ∧
    (∀ attrs, normalizeAttrsIx T fuel attrs = normalizeAttrs T.list fuel attrs) := by
  have hattrs : ∀ fuel, (∀ t, normalizeTypeIx T fuel t = normalizeType T.list fuel t) →
      ∀ attrs, normalizeAttrsIx T fuel attrs = normalizeAttrs T.list fuel attrs := by
    intro fuel ht attrs
    induction attrs with
    | nil => simp only [normalizeAttrsIx, normalizeAttrs]
    | cons p rest ih =>
      obtain ⟨k, ⟨t, req, anns⟩⟩ := p
      simp only [normalizeAttrsIx, normalizeAttrs, ht t, ih]
  intro fuel
  induction fuel with
  | zero =>
    have ht : ∀ t, normalizeTypeIx T 0 t = normalizeType T.list 0 t := fun _ => by
      simp only [normalizeTypeIx, normalizeType]
    exact ⟨ht, hattrs 0 ht⟩
  | succ fuel ih =>
    have ht : ∀ t, normalizeTypeIx T (fuel + 1) t = normalizeType T.list (fuel + 1) t := by
      intro t
      simp only [normalizeTypeIx, normalizeType, T.size_eq,
        chaseIx_eq T _ ∅ [] (fun _ => by simp) t, ih.1, ih.2]
    exact ⟨ht, hattrs (fuel + 1) ht⟩

theorem normalizeTypeIx_eq (T : TypeDefs) (fuel : Nat) (t : SchemaType) :
    normalizeTypeIx T fuel t = normalizeType T.list fuel t := (normalizeIx_eq T fuel).1 t

/-- `chaseContext`. -/
def chaseContextIx (T : TypeDefs) (id : String) (bound : Nat) :
    Nat → Nat → SchemaType → Except String SchemaType
  | 0, _, t => .ok t
  | fuel + 1, steps, t =>
    match t with
    | .commonRef n =>
      if steps + 1 > bound then
        .error s!"action `{escapedActionId id}` context reference is cyclic and cannot be resolved"
      else match T.find n with
        | some next => chaseContextIx T id bound fuel (steps + 1) next
        | none => .ok t
    | _ => .ok t

theorem chaseContextIx_eq (T : TypeDefs) (id : String) (bound : Nat) :
    ∀ fuel steps t,
      chaseContextIx T id bound fuel steps t = chaseContext T.list id bound fuel steps t
  | 0, _, _ => rfl
  | fuel + 1, steps, t => by
    cases t with
    | commonRef n =>
      simp only [chaseContextIx, chaseContext, T.find_eq n]
      split
      · rfl
      · cases T.list.lookup n with
        | none => rfl
        | some next => exact chaseContextIx_eq T id bound fuel (steps + 1) next
    | _ => rfl

/-- `inlineContext`. -/
def inlineContextIx (D : DefsIx) (T : TypeDefs) (ns : Option String)
    (id : String) (context : SchemaType) : Except String (Option SchemaType) := do
  let resolved ← resolveTypeIx D ns context
  match resolved with
  | .commonRef _ =>
    let bound := T.size + 1
    let terminal ← chaseContextIx T id bound (bound + 1) 0 resolved
    let depth := T.nodes + typeNodes terminal + 1
    match normalizeTypeIx T depth terminal with
    | .ok t => return some t
    | .error m => throw s!"action `{escapedActionId id}`: {m}"
  | _ => return none

theorem inlineContextIx_eq (D : DefsIx) (T : TypeDefs) (ns : Option String) (id : String)
    (context : SchemaType) :
    inlineContextIx D T ns id context = inlineContext D.toDefs T.list ns id context := by
  simp only [inlineContextIx, inlineContext, resolveTypeIx_eq, chaseContextIx_eq,
    normalizeTypeIx_eq, T.size_eq, T.nodes_eq]

/-- The update of the action `key`, as `look` finds it, when `inlineStep` replaces it. -/
def inlineAt (D : DefsIx) (T : TypeDefs) (selected : Option String → String → Bool)
    (look : Option String → String → Option ActionDef) (key : Option String × String) :
    Except String (Option Update) :=
  let (ns, id) := key
  if selected ns id then
    match look ns id with
    | some a =>
      match a.appliesTo with
      | some ap =>
        if (contextReferenceName ap.context).isSome then
          match inlineContextIx D T ns id ap.context with
          | .ok (some t) =>
            .ok (some ((ns, id), { a with appliesTo := some { ap with context := t } }))
          | .ok none => .ok none
          | .error e => .error e
        else .ok none
      | none => .ok none
    | none => .ok none
  else .ok none

theorem inlineStep_eq (D : DefsIx) (T : TypeDefs) (selected : Option String → String → Bool)
    (out : Fragment) (key : Option String × String) :
    inlineStep D.toDefs T.list selected out key =
      (inlineAt D T selected (actionAt out) key).map (applyUpdate out) := by
  obtain ⟨ns, id⟩ := key
  simp only [inlineStep, inlineAt, inlineContextIx_eq]
  split
  · cases actionAt out ns id with
    | none => rfl
    | some a =>
      simp only
      cases a.appliesTo with
      | none => rfl
      | some ap =>
        simp only
        split
        · cases inlineContext D.toDefs T.list ns id ap.context with
          | error e => rfl
          | ok o => cases o <;> rfl
        · rfl
  · rfl

theorem inlineAt_ok {D : DefsIx} {T : TypeDefs} {selected : Option String → String → Bool}
    {look : Option String → String → Option ActionDef} {key c : Option String × String}
    {a' : ActionDef} (h : inlineAt D T selected look key = .ok (some (c, a'))) :
    c = key ∧ (look key.1 key.2).isSome := by
  obtain ⟨ns, id⟩ := key
  simp only [inlineAt] at h
  split at h
  · cases hl : look ns id with
    | none => rw [hl] at h; cases h
    | some a =>
      rw [hl] at h
      simp only at h
      cases hap : a.appliesTo with
      | none => rw [hap] at h; cases h
      | some ap =>
        rw [hap] at h
        simp only at h
        split at h
        · cases hi : inlineContextIx D T ns id ap.context with
          | error e => rw [hi] at h; cases h
          | ok o =>
            rw [hi] at h
            cases o with
            | none => cases h
            | some t =>
              simp only [Except.ok.injEq, Option.some.injEq] at h
              exact ⟨(Prod.mk.inj h).1.symm, rfl⟩
        · cases h
  · cases h

theorem inlineAt_congr {D : DefsIx} {T : TypeDefs} {selected : Option String → String → Bool}
    {look look' : Option String → String → Option ActionDef} {key : Option String × String}
    (h : look key.1 key.2 = look' key.1 key.2) :
    inlineAt D T selected look key = inlineAt D T selected look' key := by
  obtain ⟨ns, id⟩ := key
  simp only at h
  simp only [inlineAt, h]

theorem look_nsIx (f : Fragment) :
    (fun ns id => ((nsIx f)[ns]?).bind fun p => p.2[id]?) = actionAt f := by
  funext ns id
  simp only [nsIx_getElem?, actionAt]
  cases getNs f ns with
  | none => rfl
  | some nd => simp only [Option.map_some, Option.bind_some, Index.lookupIndex_getElem?]

/-- `inlineSelectedContexts` with `DefsIx` and `TypeDefs`, finding the actions in hash indices
and replacing them in one pass when the actions are distinct and in strictly increasing order in
each namespace, and folding otherwise. -/
def inlineSelectedContextsImpl (f : Fragment) (selected : Option String → String → Bool) :
    Except String Fragment :=
  if !anyReference f selected then .ok f
  else
    match resolvedDefs f with
    | .error e => .error s!"resolve schema type references: {e}"
    | .ok defs =>
      let D := DefsIx.ofFragment f
      let T := TypeDefs.ofList defs
      let keys := actionKeys f
      if Index.nodupImpl keys && allAscending f then
        let ix := nsIx f
        let look := fun ns id => (ix[ns]?).bind fun p => p.2[id]?
        (keys.mapM (inlineAt D T selected look)).map
          fun ups => withUpdatesIx f ix (ups.filterMap id)
      else keys.foldlM (fun out key => (inlineAt D T selected (actionAt out) key).map
        (applyUpdate out)) f

@[csimp]
theorem inlineSelectedContexts_eq_impl :
    @inlineSelectedContexts = @inlineSelectedContextsImpl := by
  funext f selected
  simp only [inlineSelectedContexts, inlineSelectedContextsImpl]
  split
  · rfl
  · split
    · rfl
    · rename_i defs _
      have hstep : inlineStep (Defs.ofFragment f) defs selected =
          fun out t => (inlineAt (DefsIx.ofFragment f) (TypeDefs.ofList defs) selected
            (actionAt out) t).map (applyUpdate out) :=
        funext fun out => funext fun t =>
          inlineStep_eq (DefsIx.ofFragment f) (TypeDefs.ofList defs) selected out t
      rw [hstep]
      split
      · rename_i hb
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hnd, hasc⟩ := hb
        have hfold := foldlM_batch_nil f
          (fun out t =>
            inlineAt (DefsIx.ofFragment f) (TypeDefs.ofList defs) selected (actionAt out) t)
          (fun t c => c = t) (ascending_of_allAscending hasc)
          (fun U t hU => inlineAt_congr (actionAt_withUpdates f U t.1 t.2 (hU t rfl)))
          (fun t c a' h => by
            obtain ⟨rfl, hs⟩ := inlineAt_ok h
            refine ⟨rfl, ?_⟩
            simp only [actionAt] at hs
            cases hg : getNs f c.1 with
            | none => rw [hg] at hs; cases hs
            | some nd => rw [hg] at hs; exact ⟨nd, rfl, hs⟩)
          (actionKeys f) (((Index.nodupImpl_iff _).mp hnd).imp
            fun {t t'} (hne : t ≠ t') c (h1 : c = t) (h2 : c = t') => hne (h1.symm.trans h2))
        rw [hfold, look_nsIx]
        simp only [withUpdatesIx_eq]
      · rfl

end Dogwood.Frontend.Augment
