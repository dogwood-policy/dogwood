import Cedar.Validation.Validator
import Dogwood.Frontend.Index

/-!
# Cedar's validator, with indexed schema lookups

`Cedar.Validation.validate` typechecks each policy in every request environment of the schema,
one or more per action, and each typecheck looks entity types and actions up in the schema's
lists (`Map.find?`, `ActionSchema.actionType?`, `ActionSchema.maybeDescendentOf`). With `n`
actions, validating a policy takes time quadratic in `n`. It also typechecks both operands of
`&&`, `||` and `if` before deciding whether it needs them, and substitutes the action into the
whole policy before typechecking it in an environment, so an environment whose action the
policy's scope excludes costs as much as one it admits.

`validateImpl` is the same validator, with three changes:

* the schema lookups go through a `SchemaIx`, hash indices built once per schema, each field
  with the proof that it is the lookup in the list;
* `typeOfI` typechecks an operand of `&&`, `||` or `if` only when the result depends on it
  (`typeOfAndL`, `typeOfOrL`, `typeOfIfL`), as Rust Cedar's typechecker does;
* `typeOfSpine` substitutes the action into a policy's conjuncts one at a time (a policy is
  the conjunction of its scope and its conditions, `Policy.toExpr`), so in an environment whose
  action the scope excludes, only the scope is substituted and typechecked.

`validate_eq_impl` proves it equal to `Cedar.Validation.validate`; its `csimp` attribute makes
the compiled code run it. `noApplicableAction_eq_impl` does the same for the frontend's
`Validate.noApplicableAction`.
-/

namespace Dogwood.Frontend.CedarIndex

open Cedar.Spec Cedar.Data Cedar.Validation

/-! ## The schema lookups -/

/-- The lookups the typechecker makes in a schema's entity types `ets` and actions `acts`, each
with the proof that it is the lookup in the list. -/
structure SchemaIx (ets : EntitySchema) (acts : ActionSchema) where
  entity : EntityType → Option EntitySchemaEntry
  entity_eq : ∀ ety, entity ety = ets.find? ety
  action : EntityUID → Option ActionSchemaEntry
  action_eq : ∀ uid, action uid = acts.find? uid
  isActionType : EntityType → Bool
  isActionType_eq : ∀ ety, isActionType ety = acts.actionType? ety
  maybeDescendentOf : EntityType → EntityType → Bool
  maybeDescendentOf_eq : ∀ ety₁ ety₂, maybeDescendentOf ety₁ ety₂ = acts.maybeDescendentOf ety₁ ety₂

namespace SchemaIx

variable {ets : EntitySchema} {acts : ActionSchema} (ix : SchemaIx ets acts)

/-- `EntitySchema.isValidEntityUID`. -/
def isValidEntityUID (uid : EntityUID) : Bool :=
  match ix.entity uid.ty with
  | .some entry => entry.isValidEntityEID uid.eid
  | .none => false

/-- `EntitySchema.contains`. -/
def containsEntity (ety : EntityType) : Bool := (ix.entity ety).isSome

/-- `EntitySchema.attrs?`. -/
def attrs? (ety : EntityType) : Option RecordType := (ix.entity ety).map EntitySchemaEntry.attrs

/-- `EntitySchema.tags?`. -/
def tags? (ety : EntityType) : Option (Option CedarType) :=
  (ix.entity ety).map EntitySchemaEntry.tags?

/-- `ActionSchema.contains`. -/
def containsAction (uid : EntityUID) : Bool := (ix.action uid).isSome

/-- `ActionSchema.descendentOf`. -/
def actionDescendentOf (uid₁ uid₂ : EntityUID) : Bool :=
  if uid₁ == uid₂
  then true
  else match ix.action uid₁ with
    | .some entry => entry.ancestors.contains uid₂
    | .none => false

/-- `TypeEnv.descendentOf`. -/
def descendentOf (ety₁ ety₂ : EntityType) : Bool :=
  if ety₁ = ety₂
  then true
  else match ix.entity ety₁ with
    | .some entry => entry.ancestors.contains ety₂
    | .none => ix.maybeDescendentOf ety₁ ety₂

@[simp]
theorem isValidEntityUID_eq (uid : EntityUID) :
    ix.isValidEntityUID uid = ets.isValidEntityUID uid := by
  simp only [isValidEntityUID, EntitySchema.isValidEntityUID, ix.entity_eq]; rfl

@[simp]
theorem containsEntity_eq (ety : EntityType) : ix.containsEntity ety = ets.contains ety := by
  simp [containsEntity, EntitySchema.contains, ix.entity_eq]

@[simp]
theorem attrs?_eq (ety : EntityType) : ix.attrs? ety = ets.attrs? ety := by
  simp [attrs?, EntitySchema.attrs?, ix.entity_eq]

@[simp]
theorem tags?_eq (ety : EntityType) : ix.tags? ety = ets.tags? ety := by
  simp [tags?, EntitySchema.tags?, ix.entity_eq]

@[simp]
theorem containsAction_eq (uid : EntityUID) : ix.containsAction uid = acts.contains uid := by
  simp [containsAction, ActionSchema.contains, ix.action_eq]

@[simp]
theorem actionDescendentOf_eq (uid₁ uid₂ : EntityUID) :
    ix.actionDescendentOf uid₁ uid₂ = acts.descendentOf uid₁ uid₂ := by
  simp only [actionDescendentOf, ActionSchema.descendentOf, ix.action_eq]; rfl

@[simp]
theorem descendentOf_eq (reqty : RequestType) (ety₁ ety₂ : EntityType) :
    ix.descendentOf ety₁ ety₂ = TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ := by
  simp only [descendentOf, TypeEnv.descendentOf, ix.entity_eq, ix.maybeDescendentOf_eq]; rfl

end SchemaIx

section Build

open scoped Dogwood.Frontend.Index

/-- The `(action type, ancestor type)` pairs of a schema's actions (`maybeDescendentOf`). -/
def actionAncestorTypes (acts : ActionSchema) : List (EntityType × EntityType) :=
  acts.toList.flatMap fun (act, entry) => entry.ancestors.toList.map fun anc => (act.ty, anc.ty)

theorem maybeDescendentOf_eq_contains (acts : ActionSchema) (ety₁ ety₂ : EntityType) :
    acts.maybeDescendentOf ety₁ ety₂ =
      (Std.HashSet.ofList (actionAncestorTypes acts)).contains (ety₁, ety₂) := by
  rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff]
  simp only [ActionSchema.maybeDescendentOf, actionAncestorTypes, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Set.any, List.contains_iff_mem, List.mem_flatMap,
    List.mem_map, Prod.mk.injEq, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨act, entry, hm, rfl, anc, ha, rfl⟩
    exact ⟨act, entry, hm, anc, ha, rfl, rfl⟩
  · rintro ⟨act, entry, hm, anc, ha, rfl, rfl⟩
    exact ⟨act, entry, hm, rfl, anc, ha, rfl⟩

theorem actionType?_eq_contains (acts : ActionSchema) (ety : EntityType) :
    acts.actionType? ety = (Std.HashSet.ofList (acts.toList.map (·.1.ty))).contains ety := by
  rw [Std.HashSet.contains_ofList]
  simp only [ActionSchema.actionType?, Map.keys, Set.any]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ List.map Prod.fst acts.toList at hx
    obtain ⟨⟨k, v⟩, hm, rfl⟩ := List.mem_map.mp hx
    exact ⟨k, v, hm, rfl⟩
  · rintro ⟨k, v, hm, rfl⟩
    exact ⟨k, List.mem_map.mpr ⟨(k, v), hm, rfl⟩, rfl⟩

/-- The lookups in hash indices built once from the schema's lists. The indices are bound as
values: a lookup function built from a fold would be eta-expanded by the compiler and rebuild
its index at every lookup. -/
def SchemaIx.build (ets : EntitySchema) (acts : ActionSchema) : SchemaIx ets acts :=
  let entities : Std.HashMap EntityType EntitySchemaEntry :=
    ets.toList.foldl (fun h p => h.insertIfNew p.1 p.2) ∅
  let actions : Std.HashMap EntityUID ActionSchemaEntry :=
    acts.toList.foldl (fun h p => h.insertIfNew p.1 p.2) ∅
  let actionTypes := Std.HashSet.ofList (acts.toList.map (·.1.ty))
  let ancestorTypes := Std.HashSet.ofList (actionAncestorTypes acts)
  { entity := fun ety => entities[ety]?
    entity_eq := Index.map_find?_eq_foldl ets
    action := fun uid => actions[uid]?
    action_eq := Index.map_find?_eq_foldl acts
    isActionType := fun ety => actionTypes.contains ety
    isActionType_eq := fun ety => (actionType?_eq_contains acts ety).symm
    maybeDescendentOf := fun ety₁ ety₂ => ancestorTypes.contains (ety₁, ety₂)
    maybeDescendentOf_eq := fun ety₁ ety₂ => (maybeDescendentOf_eq_contains acts ety₁ ety₂).symm }

end Build

/-! ## The typechecker

Each definition is its namesake in `Cedar.Validation`, with the schema lookups through `ix` and,
in `typeOfIfL`, `typeOfAndL` and `typeOfOrL`, the operands the result may not need as thunks. -/

/-- `Cedar.Validation.typeOfIf`, with the branches as thunks: only the ones the condition's type
selects are typechecked. -/
def typeOfIfL (r₁ : TypedExpr × Capabilities) (r₂ r₃ : Unit → ResultType) : ResultType :=
  let c₁ := r₁.snd
  match r₁.fst.typeOf with
  | .bool .tt  => do
    let (ty₂, c₂) ← r₂ ()
    ok (.ite r₁.fst ty₂ ty₂ ty₂.typeOf) (c₁ ∪ c₂)
  | .bool .ff => do
    let (ty₃, c₃) ← r₃ ()
    ok (.ite r₁.fst ty₃ ty₃ ty₃.typeOf) c₃
  | .bool .anyBool => do
    let (ty₂, c₂) ← r₂ ()
    let (ty₃, c₃) ← r₃ ()
    match ty₂.typeOf ⊔ ty₃.typeOf with
    | .some ty => ok (.ite r₁.fst ty₂ ty₃ ty) ((c₁ ∪ c₂) ∩ c₃)
    | .none    => err (.lubErr ty₂.typeOf ty₃.typeOf)
  | ty₁ => err (.unexpectedType ty₁)

/-- `Cedar.Validation.typeOfAnd`, with the right operand as a thunk: not typechecked when the left
one has type `false`. -/
def typeOfAndL (r₁ : TypedExpr × Capabilities) (r₂ : Unit → ResultType) : ResultType :=
  let c₁ := r₁.snd
  match r₁.fst.typeOf with
  | .bool .ff  => ok r₁.fst
  | .bool ty₁  => do
    let (ty₂, c₂) ← r₂ ()
    let ok ty (c := ∅) := ok (TypedExpr.and r₁.fst ty₂ ty) c
    match ty₂.typeOf with
    | .bool .ff     => ok (.bool .ff)
    | .bool .tt     => ok (.bool ty₁) (c₁ ∪ c₂)
    | .bool _       => ok (.bool .anyBool) (c₁ ∪ c₂)
    | _             => err (.unexpectedType ty₂.typeOf)
  | ty₁        => err (.unexpectedType ty₁)

/-- `Cedar.Validation.typeOfOr`, with the right operand as a thunk: not typechecked when the left
one has type `true`. -/
def typeOfOrL (r₁ : TypedExpr × Capabilities) (r₂ : Unit → ResultType) : ResultType :=
  let c₁ := r₁.snd
  match r₁.fst.typeOf with
  | .bool .tt  => ok r₁.fst
  | .bool .ff  => do
    let (ty₂, c₂) ← r₂ ()
    let ok ty (c := ∅) := ok (TypedExpr.or r₁.fst ty₂ ty) c
    match ty₂.typeOf with
    | .bool _       => ok ty₂.typeOf c₂
    | _             => err (.unexpectedType ty₂.typeOf)
  | .bool _    => do
    let (ty₂, c₂) ← r₂ ()
    let ok ty (c := ∅) := ok (TypedExpr.or r₁.fst ty₂ ty) c
    match ty₂.typeOf with
    | .bool .tt     => ok (.bool .tt)
    | .bool .ff     => ok (.bool .anyBool) c₁
    | .bool _       => ok (.bool .anyBool) (c₁ ∩ c₂)
    | _             => err (.unexpectedType ty₂.typeOf)
  | ty₁        => err (.unexpectedType ty₁)

theorem typeOfIfL_eq (r₁ : TypedExpr × Capabilities) (r₂ r₃ : Unit → ResultType) :
    typeOfIfL r₁ r₂ r₃ = typeOfIf r₁ (r₂ ()) (r₃ ()) := rfl

theorem typeOfAndL_eq (r₁ : TypedExpr × Capabilities) (r₂ : Unit → ResultType) :
    typeOfAndL r₁ r₂ = typeOfAnd r₁ (r₂ ()) := rfl

theorem typeOfOrL_eq (r₁ : TypedExpr × Capabilities) (r₂ : Unit → ResultType) :
    typeOfOrL r₁ r₂ = typeOfOr r₁ (r₂ ()) := rfl

section Typechecker

variable {ets : EntitySchema} {acts : ActionSchema} (ix : SchemaIx ets acts) (reqty : RequestType)

/-- `Cedar.Validation.typeOfLit`. -/
def typeOfLitI (p : Prim) : ResultType :=
  let ok := ok ∘ TypedExpr.lit p
  match p with
  | .bool true     => ok (.bool .tt)
  | .bool false    => ok (.bool .ff)
  | .int _         => ok .int
  | .string _      => ok .string
  | .entityUID uid =>
    if ix.isValidEntityUID uid || ix.containsAction uid
    then ok (.entity uid.ty)
    else err (.unknownEntity uid.ty)

/-- `Cedar.Validation.actionUID?`. -/
def actionUID?I (x : Expr) : Option EntityUID := do
  let uid ← entityUID? x
  if ix.containsAction uid then .some uid else .none

/-- `Cedar.Validation.typeOfInₑ`. -/
def typeOfInₑI (ety₁ ety₂ : EntityType) (x₁ x₂ : Expr) : BoolType :=
  match actionUID?I ix x₁, entityUID? x₂ with
  | .some uid₁, .some uid₂ =>
    if ix.actionDescendentOf uid₁ uid₂
    then .tt
    else .ff
  | _, _ =>
    if ix.descendentOf ety₁ ety₂
    then .anyBool
    else .ff

/-- `Cedar.Validation.typeOfInₛ`. -/
def typeOfInₛI (ety₁ ety₂ : EntityType) (x₁ x₂ : Expr) : BoolType :=
  match actionUID?I ix x₁, entityUIDs? x₂ with
  | .some uid₁, .some uids =>
    if uids.any (ix.actionDescendentOf uid₁ ·)
    then .tt
    else .ff
  | _, _ =>
    if ix.descendentOf ety₁ ety₂
    then .anyBool
    else .ff

/-- `Cedar.Validation.typeOfHasTag`. -/
def typeOfHasTagI (ety : EntityType) (x : Expr) (t : Expr) (c : Capabilities) :
    Except TypeError (CedarType × Capabilities) :=
  match ix.tags? ety with
  | .some .none     => ok (.bool .ff)
  | .some (.some _) =>
    if (x, .tag t) ∈ c
    then ok (.bool .tt)
    else ok (.bool .anyBool) (Capabilities.singleton x (.tag t))
  | .none           =>
    if ix.isActionType ety
    then ok (.bool .ff)
    else err (.unknownEntity ety)

/-- `Cedar.Validation.typeOfGetTag`. -/
def typeOfGetTagI (ety : EntityType) (x : Expr) (t : Expr) (c : Capabilities) :
    Except TypeError (CedarType × Capabilities) :=
  match ix.tags? ety with
  | .some .none      => err (.tagNotFound ety t)
  | .some (.some ty) => if (x, .tag t) ∈ c then ok ty else err (.tagNotFound ety t)
  | .none            => err (.unknownEntity ety)

/-- `Cedar.Validation.typeOfBinaryApp`. -/
def typeOfBinaryAppI (op₂ : BinaryOp) (ty₁ ty₂ : TypedExpr) (x₁ x₂ : Expr) (c : Capabilities) :
    ResultType :=
  let ok ty (c := ∅) := ok (TypedExpr.binaryApp op₂ ty₁ ty₂ ty) c
  match op₂, ty₁.typeOf, ty₂.typeOf with
  | .eq, _, _                               => typeOfEq ty₁ ty₂ x₁ x₂
  | .mem, .entity ety₁, .entity ety₂        => ok (.bool (typeOfInₑI ix ety₁ ety₂ x₁ x₂))
  | .mem, .entity ety₁, .set (.entity ety₂) => ok (.bool (typeOfInₛI ix ety₁ ety₂ x₁ x₂))
  | .hasTag, .entity ety₁, .string          => do
    let (ty, c) ← typeOfHasTagI ix ety₁ x₁ x₂ c
    ok ty c
  | .getTag, .entity ety₁, .string          => do
    let (ty, c) ← typeOfGetTagI ix ety₁ x₁ x₂ c
    ok ty c
  | .less,   .int, .int                     => ok (.bool .anyBool)
  | .less, (.ext .datetime), (.ext .datetime) => ok (.bool .anyBool)
  | .less, (.ext .duration), (.ext .duration) => ok (.bool .anyBool)
  | .lessEq, .int, .int                     => ok (.bool .anyBool)
  | .lessEq,  (.ext .datetime), (.ext .datetime) => ok (.bool .anyBool)
  | .lessEq,  (.ext .duration), (.ext .duration) => ok (.bool .anyBool)
  | .add,    .int, .int                     => ok .int
  | .sub,    .int, .int                     => ok .int
  | .mul,    .int, .int                     => ok .int
  | .contains, .set ty₃, _                  => do
    let (ty, c) ← ifLubThenBool ty₂.typeOf ty₃
    ok ty c
  | .containsAll, .set ty₃, .set ty₄        => do
    let (ty, c) ← ifLubThenBool ty₃ ty₄
    ok ty c
  | .containsAny, .set ty₃, .set ty₄        => do
    let (ty, c) ← ifLubThenBool ty₃ ty₄
    ok ty c
  | _, _, _                                 => err (.unexpectedType ty₁.typeOf)

/-- `Cedar.Validation.typeOfHasAttr`. -/
def typeOfHasAttrI (ty : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities) : ResultType :=
  let ok ty₂ (c := ∅) := ok (TypedExpr.hasAttr  ty a ty₂) c
  match ty.typeOf with
  | .record rty => do
    let (ty', c) ← hasAttrInRecord rty x a c true
    ok ty' c
  | .entity ety =>
    match ix.attrs? ety with
    | .some rty => do
      let (ty', c) ← hasAttrInRecord rty x a c false
      ok ty' c
    | .none     =>
      if ix.isActionType ety
      then ok (.bool .ff)
      else err (.unknownEntity ety)
  | _           => err (.unexpectedType ty.typeOf)

/-- `Cedar.Validation.typeOfGetAttr`. -/
def typeOfGetAttrI (ty : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities) : ResultType :=
  let ok ty₂ (c := ∅) := ok (TypedExpr.getAttr ty a ty₂) c
  match ty.typeOf with
  | .record rty => do
    let (ty', c) ← getAttrInRecord ty.typeOf rty x a c
    ok ty' c
  | .entity ety =>
    match ix.attrs? ety with
    | .some rty => do
      let (ty', c) ← getAttrInRecord ty.typeOf rty x a c
      ok ty' c
    | .none     => err (.unknownEntity ety)
  | _           => err (.unexpectedType ty.typeOf)

/-- `Cedar.Validation.typeOfExtHasAttr`. -/
def typeOfExtHasAttrI (ty₁ : TypedExpr) (x₁ : Expr) (attrs : List Attr) (c : Capabilities) :
    Except TypeError (BoolType × Capabilities) :=
  match attrs with
  | [] => .ok (.anyBool, ∅)
  | [a] => do
    let (tyHas, ci) ← typeOfHasAttrI ix ty₁ x₁ a c
    match tyHas.typeOf with
    | .bool bty => .ok (bty, ci)
    | _         => .ok (.anyBool, ci)
  | a :: rest => do
    let (tyHas, ci) ← typeOfHasAttrI ix ty₁ x₁ a c
    match tyHas.typeOf with
    | .bool .ff => .ok (.ff, ci)
    | _ =>
      let (tyNext, _) ← typeOfGetAttrI ix ty₁ x₁ a (c ∪ ci)
      let nextExpr := Expr.getAttr x₁ a
      let (bty, c') ← typeOfExtHasAttrI tyNext nextExpr rest (c ∪ ci)
      match bty with
      | .ff => .ok (.ff, ∅)
      | .tt =>
        match tyHas.typeOf with
        | .bool hasBty => .ok (hasBty, ci ∪ c')
        | _            => .ok (.anyBool, ci ∪ c')
      | .anyBool => .ok (.anyBool, ci ∪ c')

/-- `Cedar.Validation.typeOf` in the environment `⟨ets, acts, reqty⟩`. -/
def typeOfI (x : Expr) (c : Capabilities) : ResultType :=
  match x with
  | .lit p => typeOfLitI ix p
  | .var v => typeOfVar v ⟨ets, acts, reqty⟩
  | .ite x₁ x₂ x₃ => do
    let (ty₁, c₁) ← typeOfI x₁ c
    typeOfIfL (ty₁, c₁) (fun _ => typeOfI x₂ (c ∪ c₁)) (fun _ => typeOfI x₃ c)
  | .and x₁ x₂ => do
    let (ty₁, c₁) ← typeOfI x₁ c
    typeOfAndL (ty₁, c₁) (fun _ => typeOfI x₂ (c ∪ c₁))
  | .or x₁ x₂ => do
    let (ty₁, c₁) ← typeOfI x₁ c
    typeOfOrL (ty₁, c₁) (fun _ => typeOfI x₂ c)
  | .unaryApp op₁ x₁ => do
    let (ty₁, _) ← typeOfI x₁ c
    typeOfUnaryApp op₁ ty₁
  | .binaryApp op₂ x₁ x₂ => do
    let (ty₁, _) ← typeOfI x₁ c
    let (ty₂, _) ← typeOfI x₂ c
    typeOfBinaryAppI ix op₂ ty₁ ty₂ x₁ x₂ c
  | .hasAttr x₁ a => do
    let (ty₁, _) ← typeOfI x₁ c
    typeOfHasAttrI ix ty₁ x₁ a c
  | .extHasAttr x₁ a as => do
    let (ty₁, _) ← typeOfI x₁ c
    let (bty, c') ← typeOfExtHasAttrI ix ty₁ x₁ (a :: as) c
    ok (TypedExpr.extHasAttr ty₁ a as (.bool bty)) c'
  | .getAttr x₁ a => do
    let (ty₁, _) ← typeOfI x₁ c
    typeOfGetAttrI ix ty₁ x₁ a c
  | .set xs => do
    let tys ← xs.mapM₁ (λ ⟨x₁, _⟩ => justType (typeOfI x₁ c))
    typeOfSet tys
  | .record axs => do
    let atys ← axs.mapM₂ (λ ⟨(a₁, x₁), _⟩ => (typeOfI x₁ c).map (λ (ty, _) => (a₁, ty)))
    ok (.record atys (.record (Map.make (atys.map (λ (a, ty) => (a, .required ty.typeOf))))))
  | .call xfn xs => do
    let tys ← xs.mapM₁ (λ ⟨x₁, _⟩ => justType (typeOfI x₁ c))
    typeOfCall xfn tys xs

/-- `typeOf (substituteAction uid x)`, substituting into the conjuncts of `x` one at a time, so
that a conjunct after one of type `false` is neither substituted into nor typechecked. -/
def typeOfSpine (uid : EntityUID) (x : Expr) (c : Capabilities) : ResultType :=
  match x with
  | .and x₁ x₂ => do
    let (ty₁, c₁) ← typeOfSpine uid x₁ c
    typeOfAndL (ty₁, c₁) (fun _ => typeOfSpine uid x₂ (c ∪ c₁))
  | x => typeOfI ix reqty (substituteAction uid x) c

end Typechecker

/-! ## Equal to Cedar's typechecker -/

section Proofs

variable {ets : EntitySchema} {acts : ActionSchema} (ix : SchemaIx ets acts) (reqty : RequestType)

theorem typeOfLitI_eq (p : Prim) : typeOfLitI ix p = typeOfLit p ⟨ets, acts, reqty⟩ := by
  cases p with
  | bool b => cases b <;> rfl
  | int => rfl
  | string => rfl
  | entityUID uid => simp [typeOfLitI, typeOfLit]

theorem actionUID?I_eq (x : Expr) : actionUID?I ix x = actionUID? x acts := by
  simp [actionUID?I, actionUID?]

theorem typeOfInₑI_eq (ety₁ ety₂ : EntityType) (x₁ x₂ : Expr) :
    typeOfInₑI ix ety₁ ety₂ x₁ x₂ = typeOfInₑ ety₁ ety₂ x₁ x₂ ⟨ets, acts, reqty⟩ := by
  simp only [typeOfInₑI, typeOfInₑ, actionUID?I_eq, SchemaIx.actionDescendentOf_eq,
    SchemaIx.descendentOf_eq ix reqty]; rfl

theorem typeOfInₛI_eq (ety₁ ety₂ : EntityType) (x₁ x₂ : Expr) :
    typeOfInₛI ix ety₁ ety₂ x₁ x₂ = typeOfInₛ ety₁ ety₂ x₁ x₂ ⟨ets, acts, reqty⟩ := by
  simp only [typeOfInₛI, typeOfInₛ, actionUID?I_eq, SchemaIx.actionDescendentOf_eq,
    SchemaIx.descendentOf_eq ix reqty]; rfl

theorem typeOfHasTagI_eq (ety : EntityType) (x t : Expr) (c : Capabilities) :
    typeOfHasTagI ix ety x t c = typeOfHasTag ety x t c ⟨ets, acts, reqty⟩ := by
  simp only [typeOfHasTagI, typeOfHasTag, SchemaIx.tags?_eq, ix.isActionType_eq]; rfl

theorem typeOfGetTagI_eq (ety : EntityType) (x t : Expr) (c : Capabilities) :
    typeOfGetTagI ix ety x t c = typeOfGetTag ety x t c ⟨ets, acts, reqty⟩ := by
  simp only [typeOfGetTagI, typeOfGetTag, SchemaIx.tags?_eq]; rfl

theorem typeOfBinaryAppI_eq (op₂ : BinaryOp) (ty₁ ty₂ : TypedExpr) (x₁ x₂ : Expr)
    (c : Capabilities) :
    typeOfBinaryAppI ix op₂ ty₁ ty₂ x₁ x₂ c =
      typeOfBinaryApp op₂ ty₁ ty₂ x₁ x₂ c ⟨ets, acts, reqty⟩ := by
  simp only [typeOfBinaryAppI, typeOfBinaryApp, typeOfInₑI_eq ix reqty, typeOfInₛI_eq ix reqty,
    typeOfHasTagI_eq ix reqty, typeOfGetTagI_eq ix reqty]; rfl

theorem typeOfHasAttrI_eq (ty : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities) :
    typeOfHasAttrI ix ty x a c = typeOfHasAttr ty x a c ⟨ets, acts, reqty⟩ := by
  simp only [typeOfHasAttrI, typeOfHasAttr, SchemaIx.attrs?_eq, ix.isActionType_eq]; rfl

theorem typeOfGetAttrI_eq (ty : TypedExpr) (x : Expr) (a : Attr) (c : Capabilities) :
    typeOfGetAttrI ix ty x a c = typeOfGetAttr ty x a c ⟨ets, acts, reqty⟩ := by
  simp only [typeOfGetAttrI, typeOfGetAttr, SchemaIx.attrs?_eq]; rfl

theorem typeOfExtHasAttrI_eq (ty₁ : TypedExpr) (x₁ : Expr) (attrs : List Attr) (c : Capabilities) :
    typeOfExtHasAttrI ix ty₁ x₁ attrs c = typeOfExtHasAttr ty₁ x₁ attrs c ⟨ets, acts, reqty⟩ := by
  match attrs with
  | [] => rfl
  | [a] => simp only [typeOfExtHasAttrI, typeOfExtHasAttr, typeOfHasAttrI_eq ix reqty]; rfl
  | a :: b :: rest =>
    simp only [typeOfExtHasAttrI, typeOfExtHasAttr, typeOfHasAttrI_eq ix reqty,
      typeOfGetAttrI_eq ix reqty, typeOfExtHasAttrI_eq _ _ (b :: rest)]; rfl

theorem typeOfI_eq (x : Expr) (c : Capabilities) :
    typeOfI ix reqty x c = typeOf x c ⟨ets, acts, reqty⟩ := by
  match x with
  | .lit p => simp only [typeOfI, typeOf, typeOfLitI_eq ix reqty]
  | .var v => simp only [typeOfI, typeOf]
  | .ite x₁ x₂ x₃ =>
    simp only [typeOfI, typeOf, typeOfIfL_eq, typeOfI_eq x₁, typeOfI_eq x₂, typeOfI_eq x₃]
  | .and x₁ x₂ => simp only [typeOfI, typeOf, typeOfAndL_eq, typeOfI_eq x₁, typeOfI_eq x₂]
  | .or x₁ x₂ => simp only [typeOfI, typeOf, typeOfOrL_eq, typeOfI_eq x₁, typeOfI_eq x₂]
  | .unaryApp op₁ x₁ => simp only [typeOfI, typeOf, typeOfI_eq x₁]
  | .binaryApp op₂ x₁ x₂ =>
    simp only [typeOfI, typeOf, typeOfI_eq x₁, typeOfI_eq x₂, typeOfBinaryAppI_eq ix reqty]
  | .hasAttr x₁ a => simp only [typeOfI, typeOf, typeOfI_eq x₁, typeOfHasAttrI_eq ix reqty]
  | .extHasAttr x₁ a as =>
    simp only [typeOfI, typeOf, typeOfI_eq x₁, typeOfExtHasAttrI_eq ix reqty]
  | .getAttr x₁ a => simp only [typeOfI, typeOf, typeOfI_eq x₁, typeOfGetAttrI_eq ix reqty]
  | .set xs =>
    have h : xs.mapM₁ (λ ⟨x₁, _⟩ => justType (typeOfI ix reqty x₁ c)) =
        xs.mapM₁ (λ ⟨x₁, _⟩ => justType (typeOf x₁ c ⟨ets, acts, reqty⟩)) := by
      unfold List.mapM₁
      congr 1; funext ⟨x₁, hx⟩
      have := List.sizeOf_lt_of_mem hx
      dsimp only
      rw [typeOfI_eq x₁]
    simp only [typeOfI, typeOf, h]
  | .record axs =>
    simp only [typeOfI, typeOf]
    congr 1
    unfold List.mapM₂
    congr 1; funext ⟨⟨a₁, x₁⟩, hx⟩
    have := hx
    dsimp only
    rw [typeOfI_eq x₁]
  | .call xfn xs =>
    have h : xs.mapM₁ (λ ⟨x₁, _⟩ => justType (typeOfI ix reqty x₁ c)) =
        xs.mapM₁ (λ ⟨x₁, _⟩ => justType (typeOf x₁ c ⟨ets, acts, reqty⟩)) := by
      unfold List.mapM₁
      congr 1; funext ⟨x₁, hx⟩
      have := List.sizeOf_lt_of_mem hx
      dsimp only
      rw [typeOfI_eq x₁]
    simp only [typeOfI, typeOf, h]
termination_by sizeOf x
decreasing_by all_goals (simp_wf; try omega)

theorem substituteAction_and (uid : EntityUID) (x₁ x₂ : Expr) :
    substituteAction uid (.and x₁ x₂) = .and (substituteAction uid x₁) (substituteAction uid x₂) := by
  simp only [substituteAction, mapOnVars]

theorem typeOfSpine_eq (uid : EntityUID) (x : Expr) (c : Capabilities) :
    typeOfSpine ix reqty uid x c = typeOf (substituteAction uid x) c ⟨ets, acts, reqty⟩ := by
  match x with
  | .and x₁ x₂ =>
    rw [typeOfSpine, substituteAction_and, typeOf]
    simp only [typeOfAndL_eq, typeOfSpine_eq uid x₁, typeOfSpine_eq uid x₂]
  | .lit _ | .var _ | .ite .. | .or .. | .unaryApp .. | .binaryApp .. | .hasAttr .. | .extHasAttr ..
  | .getAttr .. | .set _ | .record _ | .call .. =>
    rw [typeOfSpine] <;> first | exact typeOfI_eq ix reqty _ c | simp

end Proofs

/-! ## The validator -/

section Validator

variable {ets : EntitySchema} {acts : ActionSchema} (ix : SchemaIx ets acts)

/-- `Cedar.Validation.checkEntities`. -/
def checkEntitiesI : Expr → Except TypeError Unit
  | .lit (.entityUID uid) =>
    if ix.isValidEntityUID uid || ix.containsAction uid
    then .ok ()
    else .error (.unknownEntity uid.ty)
  | .unaryApp (.is ety) x₁ =>
    if ix.containsEntity ety || ix.isActionType ety
    then checkEntitiesI x₁
    else .error (.unknownEntity ety)
  | .lit _ | .var _ => .ok ()
  | .ite x₁ x₂ x₃ => do
    checkEntitiesI x₁
    checkEntitiesI x₂
    checkEntitiesI x₃
  | .binaryApp _ x₁ x₂
  | .and x₁ x₂
  | .or x₁ x₂ => do
    checkEntitiesI x₁
    checkEntitiesI x₂
  | .getAttr x₁ _
  | .hasAttr x₁ _
  | .extHasAttr x₁ _ _
  | .unaryApp _ x₁ =>
    checkEntitiesI x₁
  | .call _ xs
  | .set xs =>
    xs.attach.forM (λ x =>
      have _ := List.sizeOf_lt_of_mem x.property
      checkEntitiesI x.val)
  | .record axs =>
    axs.attach₂.forM (checkEntitiesI ·.val.snd)

/-- `Cedar.Validation.typecheckPolicy`, of the policy `pid` with the expression `x`. -/
def typecheckExprI (pid : PolicyID) (x : Expr) (reqty : RequestType) :
    Except ValidationError TypedExpr :=
  match typeOfSpine ix reqty reqty.action x ∅ with
  | .ok (tx, _) =>
    if tx.typeOf ⊑ .bool .anyBool
    then .ok tx
    else .error (.typeError pid (.unexpectedType tx.typeOf))
  | .error e => .error (.typeError pid e)

end Validator

/-- `Cedar.Validation.typecheckPolicyWithEnvironments typecheckPolicy`. -/
def typecheckPolicyWithEnvironmentsI (schema : Schema) (ix : SchemaIx schema.ets schema.acts)
    (policy : Policy) : ValidationResult := do
  let x := policy.toExpr
  (checkEntitiesI ix x).mapError (.typeError policy.id)
  let policyTypes ← schema.environments.mapM fun env => typecheckExprI ix policy.id x env.reqty
  if allFalse policyTypes then .error (.impossiblePolicy policy.id) else .ok ()

/-- `Cedar.Validation.validate`, with the schema's lookups indexed once. -/
def validateImpl (policies : Policies) (schema : Schema) : ValidationResult :=
  let ix := SchemaIx.build schema.ets schema.acts
  policies.forM (typecheckPolicyWithEnvironmentsI schema ix ·)

section Equal

variable {ets : EntitySchema} {acts : ActionSchema} (ix : SchemaIx ets acts)

theorem checkEntitiesI_eq (x : Expr) : checkEntitiesI ix x = checkEntities ⟨ets, acts⟩ x := by
  match x with
  | .lit (.entityUID uid) => simp [checkEntitiesI, checkEntities]
  | .lit (.bool _) | .lit (.int _) | .lit (.string _) | .var _ =>
    simp only [checkEntitiesI, checkEntities]
  | .unaryApp (.is ety) x₁ => simp [checkEntitiesI, checkEntities, checkEntitiesI_eq x₁, ix.isActionType_eq]
  | .unaryApp .not x₁ | .unaryApp .neg x₁ | .unaryApp .isEmpty x₁ | .unaryApp (.like _) x₁ =>
    simp only [checkEntitiesI, checkEntities, checkEntitiesI_eq x₁]
  | .ite x₁ x₂ x₃ =>
    simp only [checkEntitiesI, checkEntities, checkEntitiesI_eq x₁, checkEntitiesI_eq x₂,
      checkEntitiesI_eq x₃]
  | .binaryApp _ x₁ x₂ | .and x₁ x₂ | .or x₁ x₂ =>
    simp only [checkEntitiesI, checkEntities, checkEntitiesI_eq x₁, checkEntitiesI_eq x₂]
  | .getAttr x₁ _ | .hasAttr x₁ _ | .extHasAttr x₁ _ _ =>
    simp only [checkEntitiesI, checkEntities, checkEntitiesI_eq x₁]
  | .set xs | .call _ xs =>
    simp only [checkEntitiesI, checkEntities]
    congr 1; funext ⟨y, hy⟩
    have := List.sizeOf_lt_of_mem hy
    exact checkEntitiesI_eq y
  | .record axs =>
    simp only [checkEntitiesI, checkEntities]
    congr 1; funext ⟨y, hy⟩
    have := hy
    exact checkEntitiesI_eq y.snd
termination_by sizeOf x
decreasing_by all_goals (simp_wf; try omega)

theorem typecheckExprI_eq (policy : Policy) (reqty : RequestType) :
    typecheckExprI ix policy.id policy.toExpr reqty = typecheckPolicy policy ⟨ets, acts, reqty⟩ := by
  simp only [typecheckExprI, typecheckPolicy, typeOfSpine_eq]; rfl

/-- Every request environment of a schema has the schema's entity types and actions: it is
determined by its request type. -/
theorem environments_reqty (schema : Schema) :
    schema.environments.map (fun env => (⟨schema.ets, schema.acts, env.reqty⟩ : TypeEnv)) =
      schema.environments := by
  simp only [Schema.environments, List.map_map]
  rfl

/-- A test of every request environment of a schema, in the environments with the schema's
entity types and actions and each one's request type. -/
theorem environments_all (schema : Schema) (f : TypeEnv → Bool) :
    schema.environments.all f =
      schema.environments.all (fun env => f ⟨schema.ets, schema.acts, env.reqty⟩) := by
  conv => lhs; rw [← environments_reqty schema]
  rw [List.all_map]
  rfl

end Equal

theorem typecheckPolicyWithEnvironmentsI_eq (schema : Schema) (ix : SchemaIx schema.ets schema.acts)
    (policy : Policy) :
    typecheckPolicyWithEnvironmentsI schema ix policy =
      typecheckPolicyWithEnvironments typecheckPolicy policy schema := by
  have hc := checkEntitiesI_eq ix policy.toExpr
  have hm : schema.environments.mapM (fun env => typecheckExprI ix policy.id policy.toExpr env.reqty) =
      schema.environments.mapM (typecheckPolicy policy) := by
    conv => rhs; rw [← environments_reqty schema]
    rw [List.mapM_map]
    congr 1; funext env
    exact typecheckExprI_eq ix policy env.reqty
  simp only [typecheckPolicyWithEnvironmentsI, typecheckPolicyWithEnvironments, hc, hm]

/-- **Cedar's validator, with indexed lookups.** The compiled code runs `validateImpl` for
`Cedar.Validation.validate` in every module that imports this one. -/
@[csimp]
theorem validate_eq_impl : @Cedar.Validation.validate = @validateImpl := by
  funext policies schema
  simp only [Cedar.Validation.validate, validateImpl, typecheckPolicyWithEnvironmentsI_eq]

end Dogwood.Frontend.CedarIndex
