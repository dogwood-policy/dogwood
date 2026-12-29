import Dogwood.Eval.SafetyFast
import Dogwood.Thm.SafetyDecide

/-!
# The near-linear safety check decides safety

`fastIsSafeB_iff`: `Dogwood.Eval.Fast.fastIsSafeB` decides `Formula.IsSafe`, and so agrees with
`isSafeB` (`fastIsSafeB_eq_isSafeB`). The proof is about the executable code itself, in four
layers:

1. **Restriction** (`bF_restricts`). The closure of a region's program, read back through the
   environment, is `Formula.Restricts`, for a seed that holds the variables bound in enclosing
   regions (`AncIn`): the rules leave those out of their premises. Binders get fresh ids
   (`WF`), so `exists` hides its binder by resolution, and a conjunction's closure splits between
   its conjuncts (`bF_and_split`).
2. **Safety** (`bF_safe`, `bT_safe`). With the levels `ext` gives each region (the parent's,
   extended at the region's depth by its closure), a region's checks and its children's hold
   exactly when `Formula.Safe` holds and the crossing checks of its free variables do (`FvOK`).
   Where a child region's free variables are not restricted, both sides are false: the child's
   checks imply its crossing checks (`bF_fv`).
3. **The worklist** (`close_get`, `solve_iff`). `close` computes the closure: a region without
   rules restricts its facts (`facts_fold`); otherwise `closeRules` propagates, each id marked
   once, each counter the number of a rule's premises still to propagate, and the fuel covering
   every pop (`Inv`, `propagate_spec`, `closeRules_get`). `solve` decides `RegionOK`.
4. **The premise table** (`table_good`). The table `fastIsSafeB` gathers from the edges holds each
   rule's premises (`GoodF`): a rule's edges are its value side's variables bound in its region
   (`bF_at`), and no other walk makes edges with its number (`bF_tags`).
-/

namespace Dogwood.Thm.Fast

open Dogwood.Spec Dogwood.Spec.Temporal Dogwood.Eval.Fast

variable {tbl : Nat → List Id}

/-! ## Horn closure -/

namespace Cl

variable {f f' : List Id} {r r' : List (Id × List Id)} {T T' S : Id → Prop}

/-- The closure is the least set containing the seeds and the facts, closed under the rules. -/
theorem least (hT : ∀ i, T i → S i) (hf : ∀ i ∈ f, S i)
    (hr : ∀ c ps, (c, ps) ∈ r → (∀ p ∈ ps, S p) → S c) : ∀ {i}, Cl f r T i → S i := by
  intro i h
  induction h with
  | base h => exact hT _ h
  | fact h => exact hf _ h
  | rule hm _ ih => exact hr _ _ hm ih

/-- The closure grows with the seeds, the facts and the rules. -/
theorem mono (hT : ∀ i, T i → T' i) (hf : ∀ i ∈ f, i ∈ f') (hr : ∀ x ∈ r, x ∈ r') :
    ∀ {i}, Cl f r T i → Cl f' r' T' i :=
  least (fun i h => .base (hT i h)) (fun i h => .fact (hf i h))
    (fun _ _ hm hps => .rule (hr _ hm) hps)

/-- Closing a closure adds nothing. -/
theorem idem : ∀ {i}, Cl f r (Cl f r T) i → Cl f r T i :=
  least (fun _ h => h) (fun _ h => .fact h) (fun _ _ hm hps => .rule hm hps)

end Cl

/-! ## Ropes and regions -/

theorem Rope.toListAux_eq {α : Type} : ∀ (r : Rope α) (acc : List α), r.toListAux acc =
    r.toListAux [] ++ acc
  | .nil, _ => rfl
  | .one _, _ => rfl
  | .app l r, acc => by
    simp only [Rope.toListAux]
    rw [Rope.toListAux_eq r acc, Rope.toListAux_eq l, Rope.toListAux_eq l (Rope.toListAux r []),
      List.append_assoc]

@[simp] theorem Rope.toList_app {α : Type} (l r : Rope α) : (Rope.app l r).toList = l.toList ++
    r.toList := by
  unfold Rope.toList; simp only [Rope.toListAux]; exact Rope.toListAux_eq l _
@[simp] theorem Rope.toList_one {α : Type} (a : α) : (Rope.one a).toList = [a] := rfl
@[simp] theorem Rope.toList_nil {α : Type} : (Rope.nil : Rope α).toList = [] := rfl

theorem Rope.foldl_eq {α β : Type} (f : β → α → β) : ∀ (r : Rope α) (init : β),
    r.foldl f init = r.toList.foldl f init
  | .nil, _ => rfl
  | .one _, _ => rfl
  | .app l r, init => by
    simp only [Rope.foldl, Rope.toList_app, List.foldl_append, Rope.foldl_eq f l, Rope.foldl_eq f r]

@[simp] theorem Rope.toList_cat {α : Type} (l r : Rope α) : (l.cat r).toList = l.toList ++
    r.toList := by
  cases l <;> cases r <;> simp [Rope.cat]

@[simp] theorem Region.app_facts (a b : Region) : (a.app b).facts = a.facts.cat b.facts := rfl
@[simp] theorem Region.app_rules (a b : Region) : (a.app b).rules = a.rules.cat b.rules := rfl
@[simp] theorem Region.app_checks (a b : Region) : (a.app b).checks = a.checks.cat b.checks := rfl
@[simp] theorem Region.app_edges (a b : Region) : (a.app b).edges = a.edges.cat b.edges := rfl
@[simp] theorem Region.app_children (a b : Region) :
    (a.app b).children = a.children.cat b.children := rfl

@[simp] theorem Region.prog_app (a b : Region) : (a.app b).prog tbl = a.prog tbl ++ b.prog tbl := by
  simp [Region.prog]

theorem Region.prog_nil {R : Region} (h : R.rules.toList = []) : R.prog tbl = [] := by
  simp [Region.prog, h]

/-! ## Environments -/

theorem Env.get?_insert (env : Env) (y : VarName) (v : Bind) (x : VarName) :
    (env.insert y v).get? x = if x = y then some v else env.get? x := by
  simp only [Env.get?, Env.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  by_cases h : x = y
  · subst h; simp
  · have : compare y x ≠ .eq := by
      intro he; exact h (Std.LawfulEqCmp.eq_of_compare he).symm
    simp [this, h]

@[simp] theorem Env.get?_empty (x : VarName) : (({} : Env)).get? x = none := by
  simp [Env.get?]

theorem Env.res_insert (env : Env) (y : VarName) (v : Bind) (x : VarName) :
    (env.insert y v).res x = if x = y then v else env.res x := by
  unfold Env.res; rw [Env.get?_insert]; split <;> rfl

@[simp] theorem Env.res_empty (x : VarName) : (({} : Env)).res x = ⟨.free x, some 0⟩ := by
  simp [Env.res]

@[simp] theorem Env.get?_collect (env : Env) (e r : Nat) (x : VarName) :
    (env.collect e r).get? x = env.get? x := rfl

@[simp] theorem Env.res_collect (env : Env) (e r : Nat) (x : VarName) :
    (env.collect e r).res x = env.res x := rfl

/-- An environment of `bF` at depth `d` with next fresh id `k`: every name it binds has a binder
id below `k` and a depth at most `d`, and distinct names have distinct ids. -/
structure WF (env : Env) (d k : Nat) : Prop where
  bound : ∀ x b, env.get? x = some b → ∃ j e, j < k ∧ e ≤ d ∧ b = ⟨.bnd j, some e⟩
  inj : ∀ x y bx by_, env.get? x = some bx → env.get? y = some by_ → bx.id = by_.id → x = y

variable {env : Env} {d k : Nat}

/-- What a name resolves to in a well-formed environment: a binder below the next fresh id, or
itself, free. -/
theorem WF.res (h : WF env d k) (x : VarName) :
    (∃ j e, j < k ∧ e ≤ d ∧ env.res x = ⟨.bnd j, some e⟩) ∨ env.res x = ⟨.free x, some 0⟩ := by
  unfold Env.res
  cases hx : env.get? x with
  | none => right; rfl
  | some b => left; simpa using h.bound x b hx

/-- Distinct names resolve to distinct ids. -/
theorem WF.res_inj (h : WF env d k) {x y : VarName} (he : (env.res x).id = (env.res y).id) :
    x = y := by
  unfold Env.res at he
  cases hx : env.get? x <;> cases hy : env.get? y <;> simp only [hx, hy, Option.getD] at he
  · cases he; rfl
  · obtain ⟨j, e, -, -, rfl⟩ := h.bound _ _ hy; cases he
  · obtain ⟨j, e, -, -, rfl⟩ := h.bound _ _ hx; cases he
  · exact h.inj _ _ _ _ hx hy he

theorem WF.res_depth (h : WF env d k) (x : VarName) : ∃ e, (env.res x).depth = some e ∧ e ≤ d := by
  rcases h.res x with ⟨j, e, -, he, hr⟩ | hr <;> rw [hr]
  · exact ⟨e, rfl, he⟩
  · exact ⟨0, rfl, Nat.zero_le _⟩

theorem WF.res_lt (h : WF env d k) (x : VarName) {j : Nat} (hj : (env.res x).id = .bnd j) :
    j < k := by
  rcases h.res x with ⟨j', e, hj', -, hr⟩ | hr <;> rw [hr] at hj <;> cases hj; exact hj'

theorem WF.mono {d' k' : Nat} (h : WF env d k) (hd : d ≤ d') (hk : k ≤ k') : WF env d' k' :=
  ⟨fun x b hx => by
    obtain ⟨j, e, hj, he, rfl⟩ := h.bound x b hx
    exact ⟨j, e, by omega, by omega, rfl⟩, h.inj⟩

/-- Binding a name to the next fresh id keeps an environment well formed. -/
theorem WF.insert (h : WF env d k) (y : VarName) (e : Nat) (he : e ≤ d) :
    WF (env.insert y ⟨.bnd k, some e⟩) d (k + 1) := by
  constructor
  · intro x b hx
    rw [Env.get?_insert] at hx
    split at hx
    · cases hx; exact ⟨k, e, by omega, he, rfl⟩
    · obtain ⟨j, e', hj, he', rfl⟩ := h.bound x b hx
      exact ⟨j, e', by omega, he', rfl⟩
  · intro x z bx bz hx hz hid
    rw [Env.get?_insert] at hx hz
    split at hx <;> split at hz
    · rename_i h1 h2
      exact h1.trans h2.symm
    · cases hx
      obtain ⟨j, e', hj, -, rfl⟩ := h.bound z bz hz
      simp at hid; omega
    · cases hz
      obtain ⟨j, e', hj, -, rfl⟩ := h.bound x bx hx
      simp at hid; omega
    · exact h.inj _ _ _ _ hx hz hid

theorem WF.empty : WF ({} : Env) d k := ⟨by simp, by simp⟩

theorem WF.collect (h : WF env d k) (e r : Nat) : WF (env.collect e r) d k :=
  ⟨fun x b hx => h.bound x b hx, fun x y bx by_ hx hy he => h.inj x y bx by_ hx hy he⟩

/-! ## Unfolding the builder -/

section Eqns
variable (env : Env) (d k : Nat)

theorem bF_and (φ ψ : Formula) : bF env d (.and φ ψ) k =
    ((bF env d ψ (bF env d φ k).1).1, (bF env d φ k).2.app (bF env d ψ (bF env d φ k).1).2) := rfl
theorem bF_not (φ : Formula) : bF env d (.not φ) k =
    ((bF env (d + 1) φ k).1, { children := .one (bF env (d + 1) φ k).2 }) := rfl
theorem bF_formerly (w : Window) (φ : Formula) : bF env d (.formerly w φ) k = bF env d φ k := rfl
theorem bF_previous (w : Window) (φ : Formula) : bF env d (.previous w φ) k = bF env d φ k := rfl
theorem bF_since (φ : Formula) (w : Window) (ψ : Formula) : bF env d (.since φ w ψ) k =
    ((bF env (d + 1) φ (bF env d ψ k).1).1,
      (bF env d ψ k).2.app { children := .one (bF env (d + 1) φ (bF env d ψ k).1).2 }) := rfl
theorem bF_pred (a : Cedar.Spec.EntityUID) (kd : String) (args : List (Path × Term)) :
    bF env d (.pred a kd args) k = (k, bArgs env d args) := rfl
theorem bF_tp (x : VarName) : bF env d (.tp x) k =
    (k, { facts := .one (env.res x).id, checks := occChecks env d false x, edges := occEdges env x
        }) :=
  rfl
theorem bF_exist (x : Binder) (φ : Formula) : bF env d (.exist x φ) k =
    ((bF (env.insert x.name ⟨.bnd k, some d⟩) d φ (k + 1)).1,
      (bF (env.insert x.name ⟨.bnd k, some d⟩) d φ (k + 1)).2.app { checks := .one (.bnd k, d) }) :=
  rfl

/-- The environments of the two operands of a binding equality restricting `x`, numbered `k`: the
value side collects the rule's premises. -/
def envL (x : VarName) (l : Term) : Env := if valueLeft x l then env.collect d k else env
def envR (x : VarName) (l : Term) : Env := if valueLeft x l then env else env.collect d k

/-- A comparison: a binding equality is the rule numbered `k`, and collects its premises while
its value side is walked. -/
theorem bF_cmp (op : CmpOp) (l r : Term) : bF env d (.cmp op l r) k =
    match op, eqRestricted? l r with
    | .eq, some x =>
      ((bT (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1).1,
        (({ rules := .one ((env.res x).id, k) } : Region).app (bT (envL env d k x l) d l (k +
            1)).2).app
          (bT (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1).2)
    | _, _ => ((bT env d r (bT env d l k).1).1, (bT env d l k).2.app (bT env d r (bT env d l
        k).1).2) :=
  rfl

end Eqns

@[simp] theorem envL_res (env : Env) (d k : Nat) (x : VarName) (l : Term) (z : VarName) :
    (envL env d k x l).res z = env.res z := by unfold envL; split <;> rfl

@[simp] theorem envR_res (env : Env) (d k : Nat) (x : VarName) (l : Term) (z : VarName) :
    (envR env d k x l).res z = env.res z := by unfold envR; split <;> rfl

theorem WF.envL (h : WF env d k) (k' : Nat) (x : VarName) (l : Term) : WF (envL env d k' x l) d k
    := by
  unfold Fast.envL; split
  · exact h.collect d k'
  · exact h

theorem WF.envR (h : WF env d k) (k' : Nat) (x : VarName) (l : Term) : WF (envR env d k' x l) d k
    := by
  unfold Fast.envR; split
  · exact h
  · exact h.collect d k'

/-! ## The premises of the rules

`GoodF tbl env d φ k` (with `GoodT` and `GoodA` for operands and aggregates): every rule the
builder makes of `φ` has as premises in `tbl` exactly the
variables of its value side bound in its own region. Those bound in an enclosing region are left
out: their restriction is decided before the rule's region is solved, and the crossing checks
require it, so they cannot change whether the condition is safe. -/

mutual

def GoodT (tbl : Nat → List Id) (env : Env) (d : Nat) : Term → Nat → Prop
  | .agg a, k => GoodA tbl env d a k
  | .arith _ l r, k => GoodT tbl env d l k ∧ GoodT tbl env d r (bT env d l k).1
  | _, _ => True

def GoodA (tbl : Nat → List Id) (env : Env) (d : Nat) : Aggregate → Nat → Prop
  | .count dom body, k | .sum _ dom body, k =>
    GoodF tbl (bindDom env (d + 1) dom k).1 (d + 1) body (bindDom env (d + 1) dom k).2

def GoodF (tbl : Nat → List Id) (env : Env) (d : Nat) : Formula → Nat → Prop
  | .and φ ψ, k => GoodF tbl env d φ k ∧ GoodF tbl env d ψ (bF env d φ k).1
  | .not φ, k => GoodF tbl env (d + 1) φ k
  | .formerly _ φ, k | .previous _ φ, k => GoodF tbl env d φ k
  | .since φ _ ψ, k => GoodF tbl env d ψ k ∧ GoodF tbl env (d + 1) φ (bF env d ψ k).1
  | .pred _ _ _, _ | .tp _, _ => True
  | .cmp op l r, k =>
    match op, eqRestricted? l r with
    | .eq, some x =>
      (∀ p, p ∈ tbl k ↔ ∃ y ∈ (valueSide x l r).fv,
        p = (env.res y).id ∧ (env.res y).depth = some d) ∧
      GoodT tbl (envL env d k x l) d l (k + 1) ∧
      GoodT tbl (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1
    | _, _ => GoodT tbl env d l k ∧ GoodT tbl env d r (bT env d l k).1
  | .exist x φ, k => GoodF tbl (env.insert x.name ⟨.bnd k, some d⟩) d φ (k + 1)

end

/-! ## The shape of the program -/

/-- The variable a comparison restricts, if it is a binding equality. -/
def ruleVar (op : CmpOp) (l r : Term) : Option VarName :=
  match op, eqRestricted? l r with
  | .eq, some x => some x
  | _, _ => none

theorem ruleVar_some {op : CmpOp} {l r : Term} {x : VarName} (h : ruleVar op l r = some x) :
    op = .eq ∧ eqRestricted? l r = some x := by
  unfold ruleVar at h; split at h <;> simp_all

/-- A binding equality restricting `x`. -/
theorem bF_cmp_some {env : Env} {d k : Nat} {op : CmpOp} {l r : Term} {x : VarName}
    (h : ruleVar op l r = some x) : bF env d (.cmp op l r) k =
      ((bT (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1).1,
        (({ rules := .one ((env.res x).id, k) } : Region).app (bT (envL env d k x l) d l (k +
            1)).2).app
          (bT (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1).2) := by
  obtain ⟨rfl, he⟩ := ruleVar_some h
  simp only [bF_cmp, he]

/-- A comparison that restricts nothing. -/
theorem bF_cmp_none {env : Env} {d k : Nat} {op : CmpOp} {l r : Term} (h : ruleVar op l r = none) :
    bF env d (.cmp op l r) k =
      ((bT env d r (bT env d l k).1).1, (bT env d l k).2.app (bT env d r (bT env d l k).1).2) := by
  rw [bF_cmp]; unfold ruleVar at h; split <;> simp_all

theorem GoodF_cmp_some {env : Env} {d k : Nat} {op : CmpOp} {l r : Term} {x : VarName}
    (h : ruleVar op l r = some x) : GoodF tbl env d (.cmp op l r) k ↔
      ((∀ p, p ∈ tbl k ↔ ∃ y ∈ (valueSide x l r).fv,
        p = (env.res y).id ∧ (env.res y).depth = some d) ∧
      GoodT tbl (envL env d k x l) d l (k + 1) ∧
      GoodT tbl (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1) := by
  obtain ⟨rfl, he⟩ := ruleVar_some h
  simp only [GoodF, he]

theorem GoodF_cmp_none {env : Env} {d k : Nat} {op : CmpOp} {l r : Term} (h : ruleVar op l r =
    none) :
    GoodF tbl env d (.cmp op l r) k ↔ (GoodT tbl env d l k ∧ GoodT tbl env d r (bT env d l k).1)
        := by
  unfold ruleVar at h; simp only [GoodF]; split <;> simp_all



/-- The ids of a region's own program satisfy `P`. -/
def ProgIn (tbl : Nat → List Id) (R : Region) (P : Id → Prop) : Prop :=
  (∀ i ∈ R.facts.toList, P i) ∧ ∀ c ps, (c, ps) ∈ R.prog tbl → P c ∧ ∀ p ∈ ps, P p

/-- The closure adds only ids the program mentions. -/
theorem Cl_own {R : Region} {P T : Id → Prop} (h : ProgIn tbl R P) :
    ∀ {i}, R.Cl tbl T i → T i ∨ P i :=
  Cl.least (S := fun i => T i ∨ P i) (fun _ h => Or.inl h) (fun i hi => Or.inr (h.1 i hi))
    (fun c ps hm _ => Or.inr (h.2 c ps hm).1)

/-- An id of the program built from `env` with fresh ids `k … k' - 1`. -/
def Own (env : Env) (k k' : Nat) (i : Id) : Prop :=
  (∃ x, i = (env.res x).id) ∨ ∃ j, k ≤ j ∧ j < k' ∧ i = .bnd j

theorem Own.mono {env : Env} {k k' k₁ k₁' : Nat} (h1 : k₁ ≤ k) (h2 : k' ≤ k₁') {i : Id} :
    Own env k k' i → Own env k₁ k₁' i
  | .inl h => .inl h
  | .inr ⟨j, hj, hj', he⟩ => .inr ⟨j, by omega, by omega, he⟩

theorem bindDom_k (env : Env) (e : Nat) : ∀ (dom : List Binder) (k : Nat), k ≤ (bindDom env e dom
    k).2
  | [], _ => Nat.le_refl _
  | _b :: dom, k => Nat.le_trans (Nat.le_succ k) (bindDom_k _ e dom (k + 1))

mutual

/-- The builder only allocates fresh ids. -/
theorem bT_k (env : Env) (d : Nat) : (t : Term) → (k : Nat) → k ≤ (bT env d t k).1
  | .var _, _ | .entity _, _ | .long _, _ | .decimal _, _ | .string _, _ | .bool _, _
  | .context _, _ | .scope _ _, _ | .wildcard, _ => Nat.le_refl _
  | .agg a, k => bA_k env d a k
  | .arith _ l r, k => Nat.le_trans (bT_k env d l k) (bT_k env d r _)

theorem bA_k (env : Env) (d : Nat) : (a : Aggregate) → (k : Nat) → k ≤ (bA env d a k).1
  | .count dom body, k | .sum _ dom body, k =>
    Nat.le_trans (bindDom_k env (d + 1) dom k) (bF_k _ (d + 1) body _)

theorem bF_k (env : Env) (d : Nat) : (φ : Formula) → (k : Nat) → k ≤ (bF env d φ k).1
  | .and φ ψ, k => Nat.le_trans (bF_k env d φ k) (bF_k env d ψ _)
  | .not φ, k => bF_k env (d + 1) φ k
  | .formerly _ φ, k | .previous _ φ, k => bF_k env d φ k
  | .since φ _ ψ, k => Nat.le_trans (bF_k env d ψ k) (bF_k env (d + 1) φ _)
  | .pred _ _ _, _ | .tp _, _ => Nat.le_refl _
  | .cmp op l r, k => by
    rw [bF_cmp]
    split
    · exact Nat.le_trans (Nat.le_succ k) (Nat.le_trans (bT_k _ d l (k + 1)) (bT_k _ d r _))
    · exact Nat.le_trans (bT_k env d l k) (bT_k env d r _)
  | .exist _ φ, k => Nat.le_trans (Nat.le_succ k) (bF_k _ d φ (k + 1))

end

/-- A comparison operand adds no facts or rules to its region: its aggregates are child regions. -/
theorem bT_prog (env : Env) (d : Nat) : (t : Term) → (k : Nat) →
    (bT env d t k).2.facts.toList = [] ∧ (bT env d t k).2.rules.toList = []
  | .var _, _ | .entity _, _ | .long _, _ | .decimal _, _ | .string _, _ | .bool _, _
  | .context _, _ | .scope _ _, _ | .wildcard, _ => ⟨rfl, rfl⟩
  | .agg (.count _ _), _ | .agg (.sum _ _ _), _ => ⟨rfl, rfl⟩
  | .arith _ l r, k => by
    have h1 := bT_prog env d l k
    have h2 := bT_prog env d r (bT env d l k).1
    exact ⟨by simp [bT, h1.1, h2.1], by simp [bT, h1.2, h2.2]⟩

theorem bT_prog' (env : Env) (d : Nat) (t : Term) (k : Nat) : (bT env d t k).2.prog tbl = [] :=
  Region.prog_nil (bT_prog env d t k).2

mutual

/-- A term the builder does not inspect contributes checks and premises only. -/
theorem fvT_shape (env : Env) (d : Nat) : (t : Term) →
    (fvT env d t).facts.toList = [] ∧ (fvT env d t).rules.toList = [] ∧ (fvT env d
        t).children.toList = []
  | .var _ => ⟨rfl, rfl, rfl⟩
  | .agg a => fvA_shape env d a
  | .arith _ l r => by
    obtain ⟨a1, a2, a3⟩ := fvT_shape env d l
    obtain ⟨b1, b2, b3⟩ := fvT_shape env d r
    simp [fvT, a1, a2, a3, b1, b2, b3]
  | .entity _ | .long _ | .decimal _ | .string _ | .bool _ | .context _ | .scope _ _ | .wildcard =>
    ⟨rfl, rfl, rfl⟩

theorem fvA_shape (env : Env) (d : Nat) : (a : Aggregate) →
    (fvA env d a).facts.toList = [] ∧ (fvA env d a).rules.toList = [] ∧ (fvA env d
        a).children.toList = []
  | .count dom body | .sum _ dom body => fvF_shape (hide env dom) d body

theorem fvF_shape (env : Env) (d : Nat) : (φ : Formula) →
    (fvF env d φ).facts.toList = [] ∧ (fvF env d φ).rules.toList = [] ∧ (fvF env d
        φ).children.toList = []
  | .and φ ψ | .since φ _ ψ => by
    obtain ⟨a1, a2, a3⟩ := fvF_shape env d φ
    obtain ⟨b1, b2, b3⟩ := fvF_shape env d ψ
    simp [fvF, a1, a2, a3, b1, b2, b3]
  | .not φ | .formerly _ φ | .previous _ φ => fvF_shape env d φ
  | .pred _ _ args => fvArgs_shape env d args
  | .cmp _ l r => by
    obtain ⟨a1, a2, a3⟩ := fvT_shape env d l
    obtain ⟨b1, b2, b3⟩ := fvT_shape env d r
    simp [fvF, a1, a2, a3, b1, b2, b3]
  | .exist x φ => fvF_shape _ d φ
  | .tp _ => ⟨rfl, rfl, rfl⟩

theorem fvArgs_shape (env : Env) (d : Nat) : (args : List (Path × Term)) →
    (fvArgs env d args).facts.toList = [] ∧ (fvArgs env d args).rules.toList = [] ∧
      (fvArgs env d args).children.toList = []
  | [] => ⟨rfl, rfl, rfl⟩
  | (_, t) :: args => by
    obtain ⟨a1, a2, a3⟩ := fvT_shape env d t
    obtain ⟨b1, b2, b3⟩ := fvArgs_shape env d args
    simp [fvArgs, a1, a2, a3, b1, b2, b3]

end

/-- A predicate's facts are the ids of its variable arguments. -/
theorem bArgs_facts (env : Env) (d : Nat) : (args : List (Path × Term)) → ∀ i,
    i ∈ (bArgs env d args).facts.toList ↔ ∃ x, (∃ p, (p, Term.var x) ∈ args) ∧ i = (env.res x).id
  | [], i => by simp [bArgs]
  | (p, t) :: args, i => by
    have ih := bArgs_facts env d args i
    cases t
    case var x =>
      simp only [bArgs, Region.app_facts, Rope.toList_cat, Rope.toList_one,
          List.mem_append,
        ih, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | ⟨y, ⟨q, hq⟩, rfl⟩)
        · exact ⟨x, ⟨p, .inl rfl⟩, rfl⟩
        · exact ⟨y, ⟨q, .inr hq⟩, rfl⟩
      · rintro ⟨y, ⟨q, hq | hq⟩, rfl⟩
        · cases hq; exact .inl rfl
        · exact .inr ⟨y, ⟨q, hq⟩, rfl⟩
    all_goals
      simp only [bArgs, Region.app_facts, Rope.toList_cat, (fvT_shape env d _).1, List.nil_append,
          ih,
        List.mem_cons]
      constructor
      · rintro ⟨y, ⟨q, hq⟩, rfl⟩; exact ⟨y, ⟨q, .inr hq⟩, rfl⟩
      · rintro ⟨y, ⟨q, hq | hq⟩, rfl⟩
        · cases hq
        · exact ⟨y, ⟨q, hq⟩, rfl⟩

theorem bArgs_rules (env : Env) (d : Nat) : (args : List (Path × Term)) →
    (bArgs env d args).rules.toList = []
  | [] => rfl
  | (_, t) :: args => by
    cases t <;> simp [bArgs, bArgs_rules env d args, (fvT_shape env d _).2.1]

theorem ProgIn.app {A B : Region} {P : Id → Prop} (hA : ProgIn tbl A P) (hB : ProgIn tbl B P) :
    ProgIn tbl (A.app B) P := by
  constructor
  · intro i hi
    simp only [Region.app_facts, Rope.toList_cat, List.mem_append] at hi
    exact hi.elim (hA.1 i) (hB.1 i)
  · intro c ps hm
    simp only [Region.prog_app, List.mem_append] at hm
    exact hm.elim (hA.2 c ps) (hB.2 c ps)

theorem ProgIn.mono {A : Region} {P Q : Id → Prop} (h : ProgIn tbl A P) (hPQ : ∀ i, P i → Q i) :
    ProgIn tbl A Q :=
  ⟨fun i hi => hPQ i (h.1 i hi), fun c ps hm => ⟨hPQ c (h.2 c ps hm).1, fun p hp => hPQ p ((h.2 c
      ps hm).2 p hp)⟩⟩

theorem ProgIn.of_nil {A : Region} {P : Id → Prop} (hf : A.facts.toList = [])
    (hr : A.rules.toList = []) : ProgIn tbl A P :=
  ⟨by simp [hf], by simp [Region.prog_nil hr]⟩

theorem bF_cmp_k {env : Env} {d k : Nat} {op : CmpOp} {l r : Term} {x : VarName}
    (h : ruleVar op l r = some x) :
    k + 1 ≤ (bT (envL env d k x l) d l (k + 1)).1 ∧
      (bT (envL env d k x l) d l (k + 1)).1 ≤ (bF env d (.cmp op l r) k).1 := by
  rw [bF_cmp_some h]
  exact ⟨bT_k _ d l (k + 1), bT_k _ d r _⟩

/-- The rule of a binding equality, and its premises. -/
theorem ruleRegion_prog (c : Id) (k : Nat) :
    ({ rules := .one (c, k) } : Region).prog tbl = [(c, tbl k)] := rfl

/-- The program of a region mentions only names' ids and its own fresh ids. -/
theorem bF_prog : (φ : Formula) → (env : Env) → (d k : Nat) → GoodF tbl env d φ k →
    ProgIn tbl (bF env d φ k).2 (Own env k (bF env d φ k).1)
  | .and φ ψ, env, d, k, hg => by
    rw [bF_and]
    have h1 := bF_k env d φ k
    have h2 := bF_k env d ψ (bF env d φ k).1
    exact (bF_prog φ env d k hg.1).mono (fun i => Own.mono (Nat.le_refl _) h2) |>.app
      ((bF_prog ψ env d _ hg.2).mono (fun i => Own.mono h1 (Nat.le_refl _)))
  | .not φ, env, d, k, _ => by rw [bF_not]; exact .of_nil rfl rfl
  | .formerly _ φ, env, d, k, hg | .previous _ φ, env, d, k, hg => bF_prog φ env d k hg
  | .since φ _ ψ, env, d, k, hg => by
    rw [bF_since]
    have h2 := bF_k env (d + 1) φ (bF env d ψ k).1
    exact ((bF_prog ψ env d k hg.1).mono (fun i => Own.mono (Nat.le_refl _) h2)).app (.of_nil rfl
        rfl)
  | .pred _ _ args, env, d, k, _ => by
    rw [bF_pred]
    refine ⟨fun i hi => ?_, by simp [Region.prog_nil (bArgs_rules env d args)]⟩
    obtain ⟨x, -, rfl⟩ := (bArgs_facts env d args i).1 hi
    exact .inl ⟨x, rfl⟩
  | .tp x, env, d, k, _ => by
    rw [bF_tp]
    exact ⟨by simp only [Rope.toList_one, List.mem_singleton]; rintro i rfl; exact .inl ⟨x, rfl⟩,
      by simp [Region.prog]⟩
  | .cmp op l r, env, d, k, hg => by
    cases hv : ruleVar op l r with
    | none =>
      rw [bF_cmp_none hv]
      exact .of_nil (by simp [(bT_prog env d l k).1, (bT_prog env d r _).1])
        (by simp [(bT_prog env d l k).2, (bT_prog env d r _).2])
    | some x =>
      have hk := bF_cmp_k (env := env) (d := d) (k := k) hv
      have hp := ((GoodF_cmp_some hv).1 hg).1
      rw [bF_cmp_some hv] at hk ⊢
      refine ⟨by simp [(bT_prog _ d l _).1, (bT_prog _ d r _).1], fun c ps hm => ?_⟩
      simp only [Region.prog_app, ruleRegion_prog, bT_prog', List.append_nil, List.mem_singleton,
        Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨.inl ⟨x, rfl⟩, fun p hp' => ?_⟩
      obtain ⟨y, -, rfl, -⟩ := (hp p).1 hp'
      exact .inl ⟨y, rfl⟩
  | .exist y φ, env, d, k, hg => by
    rw [bF_exist]
    have h1 := bF_k (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)
    refine ProgIn.app ((bF_prog φ _ d (k + 1) hg).mono fun i hi => ?_) (.of_nil rfl rfl)
    rcases hi with ⟨x, rfl⟩ | ⟨j, hj, hj', rfl⟩
    · rw [Env.res_insert]
      split
      · exact .inr ⟨k, Nat.le_refl _, by omega, rfl⟩
      · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨j, by omega, hj', rfl⟩

/-! ## The closure of a region is the restriction closure -/

theorem Cl_of_nil {R : Region} {T : Id → Prop} (hf : R.facts.toList = []) (hr : R.rules.toList = [])
    {i : Id} : R.Cl tbl T i ↔ T i := by
  constructor
  · exact Cl.least (fun _ h => h) (by simp [hf]) (by simp [Region.prog_nil hr])
  · exact .base

theorem Cl_facts {R : Region} {T : Id → Prop} (hr : R.rules.toList = []) {i : Id} :
    R.Cl tbl T i ↔ T i ∨ i ∈ R.facts.toList := by
  constructor
  · exact Cl.least (S := fun i => T i ∨ i ∈ R.facts.toList) (fun _ h => .inl h) (fun _ h => .inr h)
      (by simp [Region.prog_nil hr])
  · rintro (h | h)
    · exact .base h
    · exact .fact h

/-- The closure of a single rule. -/
theorem Cl_one {R : Region} {T : Id → Prop} {c : Id} {ps : List Id} (hf : R.facts.toList = [])
    (hr : R.prog tbl = [(c, ps)]) {i : Id} :
    R.Cl tbl T i ↔ T i ∨ (i = c ∧ ∀ p ∈ ps, T p) := by
  constructor
  · intro h
    induction h with
    | base h => exact .inl h
    | fact h => simp [hf] at h
    | @rule c' ps' hm _ ih =>
      simp only [hr, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine .inr ⟨rfl, fun p hp => ?_⟩
      rcases ih p hp with h | ⟨-, h⟩
      · exact h
      · exact h p hp
  · rintro (h | ⟨rfl, hps⟩)
    · exact .base h
    · exact .rule (by simp [hr]) fun p hp => .base (hps p hp)

theorem Cl_app_nil {A B : Region} {T : Id → Prop} (hf : B.facts.toList = []) (hr : B.rules.toList
    = [])
    {i : Id} : (A.app B).Cl tbl T i ↔ A.Cl tbl T i := by
  simp [Region.Cl, hf, Region.prog_nil hr]

theorem WF.res_ne {env : Env} {d k : Nat} (hwf : WF env d k) {j : Nat} (hj : k ≤ j) (z : VarName) :
    (env.res z).id ≠ .bnd j := by
  intro h; have := hwf.res_lt z h; omega

theorem valueSide_fv_sub (x : VarName) (l r : Term) : ∀ y ∈ (valueSide x l r).fv, y ∈ l.fv ++ r.fv
    := by
  intro y hy
  unfold valueSide at hy
  split at hy
  · split at hy <;> simp_all
  · simp_all

/-- The variables of `V` bound in a region enclosing the one at depth `d` are in `T`. -/
def AncIn (env : Env) (d : Nat) (V : List VarName) (T : Id → Prop) : Prop :=
  ∀ y ∈ V, ∀ e, (env.res y).depth = some e → e < d → T (env.res y).id

/-- More variables bound outside, or a larger seed. -/
theorem AncIn.mono {env : Env} {d : Nat} {V V' : List VarName} {T T' : Id → Prop}
    (h : AncIn env d V T) (hV : ∀ y ∈ V', y ∈ V) (hT : ∀ i, T i → T' i) : AncIn env d V' T' :=
  fun y hy e he hlt => hT _ (h y (hV y hy) e he hlt)

/-- A body's variables bound outside an `exists`, from the condition's. -/
theorem AncIn.exist {env : Env} {d k : Nat} {y : Binder} {φ : Formula} {T : Id → Prop}
    (h : AncIn env d (Formula.exist y φ).fv T) :
    AncIn (env.insert y.name ⟨.bnd k, some d⟩) d φ.fv T := by
  intro z hz e he hlt
  rw [Env.res_insert] at he ⊢
  split at he
  · cases he; omega
  · rename_i hne
    simp only [hne, ite_false]
    exact h z (by simp [Formula.fv, hz, hne]) e he hlt

theorem bF_restricts : (φ : Formula) → (env : Env) → (d k : Nat) → WF env d k →
    GoodF tbl env d φ k → (T : Id → Prop) →
    (∀ j, k ≤ j → j < (bF env d φ k).1 → ¬ T (.bnd j)) → AncIn env d φ.fv T → ∀ x,
    ((bF env d φ k).2.Cl tbl T (env.res x).id ↔
      T (env.res x).id ∨ φ.Restricts (fun z => T (env.res z).id) x)
  | .pred _ _ args, env, d, k, hwf, _, T, _, _, x => by
    rw [bF_pred, Cl_facts (bArgs_rules env d args), bArgs_facts]
    simp only [Formula.Restricts]
    constructor
    · rintro (h | ⟨z, hz, he⟩)
      · exact .inl h
      · exact .inr (hwf.res_inj he ▸ hz)
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨x, h, rfl⟩
  | .tp y, env, d, k, hwf, _, T, _, _, x => by
    rw [bF_tp, Cl_facts rfl]
    simp only [Formula.Restricts, Rope.toList_one, List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr (hwf.res_inj h)
    · rintro (h | rfl)
      · exact .inl h
      · exact .inr rfl
  | .cmp op l r, env, d, k, hwf, hg, T, _, hA, x => by
    cases hv : ruleVar op l r with
    | none =>
      rw [bF_cmp_none hv, Cl_of_nil (by simp [(bT_prog env d l k).1, (bT_prog env d r _).1])
        (by simp [(bT_prog env d l k).2, (bT_prog env d r _).2])]
      unfold ruleVar at hv
      cases op <;> simp only [Formula.Restricts] <;> try simp
      split at hv <;> simp_all
    | some x₀ =>
      obtain ⟨rfl, he⟩ := ruleVar_some hv
      have hp := ((GoodF_cmp_some hv).1 hg).1
      rw [bF_cmp_some hv, Cl_one (c := (env.res x₀).id) (ps := tbl k)
        (by simp [(bT_prog _ d l _).1, (bT_prog _ d r _).1])
        (by simp [Region.prog_app, ruleRegion_prog, bT_prog'])]
      simp only [Formula.Restricts, he, Option.some.injEq]
      -- The rule's premises are its value side's variables bound here; the others are in `T`.
      have hps : (∀ p ∈ tbl k, T p) ↔ ∀ y ∈ (valueSide x₀ l r).fv, T (env.res y).id := by
        constructor
        · intro h y hy
          obtain ⟨e, hde, hed⟩ := hwf.res_depth y
          by_cases hlt : e < d
          · exact hA y (by simpa [Formula.fv] using valueSide_fv_sub x₀ l r y hy) e hde hlt
          · exact h _ ((hp _).2 ⟨y, hy, rfl, by rw [hde]; congr; omega⟩)
        · intro h p hpk
          obtain ⟨y, hy, rfl, -⟩ := (hp p).1 hpk
          exact h y hy
      rw [hps]
      constructor
      · rintro (h | ⟨he', hps⟩)
        · exact .inl h
        · cases hwf.res_inj he'; exact .inr ⟨rfl, hps⟩
      · rintro (h | ⟨rfl, hps⟩)
        · exact .inl h
        · exact .inr ⟨rfl, hps⟩
  | .not φ, env, d, k, _, _, T, _, _, x => by
    rw [bF_not, Cl_of_nil rfl rfl]
    simp [Formula.Restricts]
  | .formerly _ φ, env, d, k, hwf, hg, T, hT, hA, x => bF_restricts φ env d k hwf hg T hT hA x
  | .previous _ φ, env, d, k, hwf, hg, T, hT, hA, x => bF_restricts φ env d k hwf hg T hT hA x
  | .since φ _ ψ, env, d, k, hwf, hg, T, hT, hA, x => by
    rw [bF_since, Cl_app_nil rfl rfl]
    have hk := bF_k env (d + 1) φ (bF env d ψ k).1
    exact bF_restricts ψ env d k hwf hg.1 T (fun j h1 h2 => hT j h1 (by rw [bF_since]; omega))
      (hA.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => h) x
  | .exist y φ, env, d, k, hwf, hg, T, hT, hA, x => by
    have hk' := bF_k (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)
    have hwf' : WF (env.insert y.name ⟨.bnd k, some d⟩) d (k + 1) := hwf.insert y.name d
        (Nat.le_refl d)
    have hT' : ∀ j, k + 1 ≤ j → j < (bF (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)).1 →
        ¬ T (.bnd j) := fun j h1 h2 => hT j (by omega) (by rw [bF_exist]; exact h2)
    have hTk : ¬ T (.bnd k) := hT k (Nat.le_refl _) (by rw [bF_exist]; omega)
    have ih := bF_restricts φ _ d (k + 1) hwf' hg T hT' hA.exist
    have hpre : (fun z => T ((env.insert y.name ⟨.bnd k, some d⟩).res z).id) =
        (fun z => z ≠ y.name ∧ T (env.res z).id) := pred_ext fun z => by
      rw [Env.res_insert]; split <;> simp_all
    rw [bF_exist, Cl_app_nil rfl rfl]
    simp only [Formula.Restricts]
    by_cases hx : x = y.name
    · subst hx
      constructor
      · intro h
        rcases Cl_own (bF_prog φ _ d (k + 1) hg) h with h | h
        · exact .inl h
        · exfalso
          rcases h with ⟨z, hz⟩ | ⟨j, hj, -, hz⟩
          · rw [Env.res_insert] at hz
            split at hz
            · exact hwf.res_ne (Nat.le_refl k) _ hz
            · rename_i hzx; exact hzx (hwf.res_inj hz).symm
          · exact hwf.res_ne (by omega) _ hz
      · rintro (h | ⟨hne, -⟩)
        · exact .base h
        · exact absurd rfl hne
    · have := ih x
      rw [Env.res_insert, ite_eq_right hx, hpre] at this
      rw [this]
      simp [hx]
  | .and φ ψ, env, d, k, hwf, hg, T, hT, hA, x => by
    have hk1 := bF_k env d φ k
    have hk2 := bF_k env d ψ (bF env d φ k).1
    have ihA := bF_restricts φ env d k hwf hg.1
    have ihB := bF_restricts ψ env d (bF env d φ k).1 (hwf.mono (Nat.le_refl _) hk1) hg.2
    have pA := bF_prog φ env d k hg.1
    have pB := bF_prog ψ env d (bF env d φ k).1 hg.2
    have hAφ : AncIn env d φ.fv T := hA.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => h
    have hAψ : AncIn env d ψ.fv T := hA.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => h
    rw [bF_and] at hT ⊢
    simp only at hT ⊢
    generalize bF env d φ k = A at ihA ihB pA pB hk1 hk2 hT ⊢
    obtain ⟨k1, A⟩ := A
    generalize bF env d ψ k1 = B at ihB pB hk2 hT ⊢
    obtain ⟨k2, B⟩ := B
    simp only at ihA ihB pA pB hk1 hk2 hT ⊢
    rw [Formula.Restricts]
    constructor
    · intro h
      right
      intro S hN hφ hψ
      let TS : Id → Prop := fun i => T i ∨ ∃ z, S z ∧ i = (env.res z).id
      have hpreS : (fun z => TS (env.res z).id) = S := pred_ext fun z =>
        ⟨by rintro (h | ⟨w, hw, he⟩); exact hN z h; exact (hwf.res_inj he) ▸ hw,
         fun h => .inr ⟨z, h, rfl⟩⟩
      have hS : ∀ z, TS (env.res z).id → S z := fun z h => congrFun hpreS z ▸ h
      have hTSA : ∀ j, k ≤ j → j < k1 → ¬ TS (.bnd j) := by
        rintro j hj hj' (h | ⟨z, -, hz⟩)
        · exact hT j hj (by omega) h
        · exact hwf.res_ne hj z hz.symm
      have hTSB : ∀ j, k1 ≤ j → j < k2 → ¬ TS (.bnd j) := by
        rintro j hj hj' (h | ⟨z, -, hz⟩)
        · exact hT j (by omega) hj' h
        · exact hwf.res_ne (by omega) z hz.symm
      have closA : ∀ z, A.Cl tbl TS (env.res z).id → S z := fun z h => by
        rcases (ihA TS hTSA (hAφ.mono (fun _ h => h) fun _ h => .inl h) z).1 h with h | h
        · exact hS z h
        · rw [hpreS] at h; exact hφ z h
      have closB : ∀ z, B.Cl tbl TS (env.res z).id → S z := fun z h => by
        rcases (ihB TS hTSB (hAψ.mono (fun _ h => h) fun _ h => .inl h) z).1 h with h | h
        · exact hS z h
        · rw [hpreS] at h; exact hψ z h
      have hU : ∀ {i}, (A.app B).Cl tbl T i → A.Cl tbl TS i ∨ B.Cl tbl TS i := by
        unfold Region.Cl
        apply Cl.least
        · intro i h; exact .inl (.base (.inl h))
        · intro i hi
          simp only [Region.app_facts, Rope.toList_cat, List.mem_append] at hi
          rcases hi with hi | hi
          · exact .inl (.fact hi)
          · exact .inr (.fact hi)
        · intro c ps hm hps
          simp only [Region.prog_app, List.mem_append] at hm
          rcases hm with hm | hm
          · refine .inl (.rule hm fun p hp => ?_)
            rcases hps p hp with h | h
            · exact h
            · rcases (pA.2 c ps hm).2 p hp with ⟨z, rfl⟩ | ⟨j, hj, hj', rfl⟩
              · exact .base (.inr ⟨z, closB z h, rfl⟩)
              · exfalso
                rcases Cl_own pB h with h | ⟨z, hz⟩ | ⟨j', hj1, -, hz⟩
                · exact hTSA j hj hj' h
                · exact hwf.res_ne hj z hz.symm
                · cases hz; omega
          · refine .inr (.rule hm fun p hp => ?_)
            rcases hps p hp with h | h
            · rcases (pB.2 c ps hm).2 p hp with ⟨z, rfl⟩ | ⟨j, hj, hj', rfl⟩
              · exact .base (.inr ⟨z, closA z h, rfl⟩)
              · exfalso
                rcases Cl_own pA h with h | ⟨z, hz⟩ | ⟨j', -, hj2, hz⟩
                · exact hTSB j hj hj' h
                · exact hwf.res_ne (by omega) z hz.symm
                · cases hz; omega
            · exact h
      rcases hU h with h | h
      · exact closA x h
      · exact closB x h
    · rintro (h | h)
      · exact .base h
      let S : VarName → Prop := fun z => (A.app B).Cl tbl T (env.res z).id
      have hsub : ∀ {R : Region} {T' : Id → Prop}, (∀ i, T' i → (A.app B).Cl tbl T i) →
          (∀ i ∈ R.facts.toList, i ∈ (A.app B).facts.toList) →
          (∀ q ∈ R.prog tbl, q ∈ (A.app B).prog tbl) → ∀ {i}, R.Cl tbl T' i → (A.app B).Cl tbl T i
              :=
        fun hT' hf hr _ h => Cl.idem (Cl.mono hT' hf hr h)
      refine h S (fun z hz => .base hz) (fun z hz => ?_) (fun z hz => ?_)
      · let T' : Id → Prop := fun i => (A.app B).Cl tbl T i ∧ ¬ ∃ j, k ≤ j ∧ j < k1 ∧ i = .bnd j
        have hpre' : (fun z => T' (env.res z).id) = S := pred_ext fun z =>
          ⟨fun h => h.1, fun h => ⟨h, by rintro ⟨j, hj, -, he⟩; exact hwf.res_ne hj z he⟩⟩
        have hA' : AncIn env d φ.fv T' := hAφ.mono (fun _ h => h) fun i h =>
          ⟨.base h, by rintro ⟨j, hj, hj', rfl⟩; exact hT j hj (by omega) h⟩
        have := (ihA T' (fun j h1 h2 hn => hn.2 ⟨j, h1, h2, rfl⟩) hA' z).2
          (.inr (by rw [hpre']; exact hz))
        exact hsub (fun i h => h.1) (fun i hi => by simp [hi]) (fun q hq => by simp [hq]) this
      · let T' : Id → Prop := fun i => (A.app B).Cl tbl T i ∧ ¬ ∃ j, k1 ≤ j ∧ j < k2 ∧ i = .bnd j
        have hpre' : (fun z => T' (env.res z).id) = S := pred_ext fun z =>
          ⟨fun h => h.1, fun h => ⟨h, by rintro ⟨j, hj, -, he⟩; exact hwf.res_ne (by omega) z he⟩⟩
        have hA' : AncIn env d ψ.fv T' := hAψ.mono (fun _ h => h) fun i h =>
          ⟨.base h, by rintro ⟨j, hj, hj', rfl⟩; exact hT j (by omega) hj' h⟩
        have := (ihB T' (fun j h1 h2 hn => hn.2 ⟨j, h1, h2, rfl⟩) hA' z).2
          (.inr (by rw [hpre']; exact hz))
        exact hsub (fun i h => h.1) (fun i hi => by simp [hi]) (fun q hq => by simp [hq]) this

/-! ## The program mentions only the free variables -/

/-- An id of the program of a condition with free variables `V`, built from `env` with fresh ids
`k … k' - 1`. -/
def OwnFv (env : Env) (k k' : Nat) (V : List VarName) (i : Id) : Prop :=
  (∃ x ∈ V, i = (env.res x).id) ∨ ∃ j, k ≤ j ∧ j < k' ∧ i = .bnd j

theorem OwnFv.mono {env : Env} {k k' k₁ k₁' : Nat} {V V' : List VarName} (h1 : k₁ ≤ k)
    (h2 : k' ≤ k₁') (hV : ∀ x ∈ V, x ∈ V') {i : Id} : OwnFv env k k' V i → OwnFv env k₁ k₁' V' i
  | .inl ⟨x, hx, he⟩ => .inl ⟨x, hV x hx, he⟩
  | .inr ⟨j, hj, hj', he⟩ => .inr ⟨j, by omega, by omega, he⟩

/-- The program of a region mentions only its free variables' ids and its own fresh ids. -/
theorem bF_progFv : (φ : Formula) → (env : Env) → (d k : Nat) → GoodF tbl env d φ k →
    ProgIn tbl (bF env d φ k).2 (OwnFv env k (bF env d φ k).1 φ.fv)
  | .and φ ψ, env, d, k, hg => by
    rw [bF_and]
    have h1 := bF_k env d φ k
    have h2 := bF_k env d ψ (bF env d φ k).1
    exact ((bF_progFv φ env d k hg.1).mono fun i => OwnFv.mono (Nat.le_refl _) h2
        (fun x hx => by simp [Formula.fv, hx])).app
      ((bF_progFv ψ env d _ hg.2).mono fun i => OwnFv.mono h1 (Nat.le_refl _)
        (fun x hx => by simp [Formula.fv, hx]))
  | .not φ, env, d, k, _ => by rw [bF_not]; exact .of_nil rfl rfl
  | .formerly _ φ, env, d, k, hg | .previous _ φ, env, d, k, hg => bF_progFv φ env d k hg
  | .since φ _ ψ, env, d, k, hg => by
    rw [bF_since]
    have h2 := bF_k env (d + 1) φ (bF env d ψ k).1
    exact ((bF_progFv ψ env d k hg.1).mono fun i => OwnFv.mono (Nat.le_refl _) h2
      (fun x hx => by simp [Formula.fv, hx])).app (.of_nil rfl rfl)
  | .pred _ _ args, env, d, k, _ => by
    rw [bF_pred]
    refine ⟨fun i hi => ?_, by simp [Region.prog_nil (bArgs_rules env d args)]⟩
    obtain ⟨x, ⟨p, hp⟩, rfl⟩ := (bArgs_facts env d args i).1 hi
    exact .inl ⟨x, mem_argsFv_of_mem hp x (by simp [Term.fv]), rfl⟩
  | .tp x, env, d, k, _ => by
    rw [bF_tp]
    exact ⟨by simp only [Rope.toList_one, List.mem_singleton]; rintro i rfl
              exact .inl ⟨x, by simp [Formula.fv], rfl⟩, by simp [Region.prog]⟩
  | .cmp op l r, env, d, k, hg => by
    cases hv : ruleVar op l r with
    | none =>
      rw [bF_cmp_none hv]
      exact .of_nil (by simp [(bT_prog env d l k).1, (bT_prog env d r _).1])
        (by simp [(bT_prog env d l k).2, (bT_prog env d r _).2])
    | some x =>
      obtain ⟨-, hx⟩ := ruleVar_some hv
      have hp := ((GoodF_cmp_some hv).1 hg).1
      rw [bF_cmp_some hv]
      refine ⟨by simp [(bT_prog _ d l _).1, (bT_prog _ d r _).1], fun c ps hm => ?_⟩
      simp only [Region.prog_app, ruleRegion_prog, bT_prog', List.append_nil, List.mem_singleton,
        Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨.inl ⟨x, by simpa [Formula.fv] using eqRestricted_mem_fv hx, rfl⟩, fun p hp' => ?_⟩
      obtain ⟨y, hy, rfl, -⟩ := (hp p).1 hp'
      exact .inl ⟨y, by simpa [Formula.fv] using valueSide_fv_sub x l r y hy, rfl⟩
  | .exist y φ, env, d, k, hg => by
    rw [bF_exist]
    have h1 := bF_k (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)
    refine ProgIn.app ((bF_progFv φ _ d (k + 1) hg).mono fun i hi => ?_) (.of_nil rfl rfl)
    rcases hi with ⟨x, hx, rfl⟩ | ⟨j, hj, hj', rfl⟩
    · rw [Env.res_insert]
      split
      · exact .inr ⟨k, Nat.le_refl _, by omega, rfl⟩
      · rename_i hne
        exact .inl ⟨x, by simp [Formula.fv, hx, hne], rfl⟩
    · exact .inr ⟨j, by omega, hj', rfl⟩

/-- Seeds the program does not mention do not matter. -/
theorem Cl_restrict {R : Region} {P T : Id → Prop} (h : ProgIn tbl R P) {i : Id} (hi : R.Cl tbl T i)
    (hP : P i) : R.Cl tbl (fun j => T j ∧ P j) i := by
  have := Cl.least (f := R.facts.toList) (r := R.prog tbl) (T := T)
    (S := fun i => P i → R.Cl tbl (fun j => T j ∧ P j) i)
    (fun i h hp => .base ⟨h, hp⟩) (fun i h _ => .fact h)
    (fun c ps hm hps _ => .rule hm fun p hp => hps p hp ((h.2 c ps hm).2 p hp)) hi
  exact this hP

/-! ## The checks -/

/-- The levels after closing the region `R` at depth `e`: an id restricted before keeps its
level, and an id the region's closure adds gets `e`. -/
noncomputable def ext (tbl : Nat → List Id) (L : Id → Option Nat) (e : Nat) (R : Region) (i : Id)
    : Option Nat :=
  open Classical in
  match L i with
  | some l => some l
  | none => if R.Cl tbl (fun j => (L j).isSome) i then some e else none

/-- Every check holds. -/
def ChecksOK (L : Id → Option Nat) (cs : List (Id × Nat)) : Prop :=
  ∀ c ∈ cs, ∃ l, L c.1 = some l ∧ l ≤ c.2

mutual

/-- What `solve` decides, with the closure of each region as `ext` gives it. -/
def RegionOK (tbl : Nat → List Id) (L : Id → Option Nat) (e : Nat) : Region → Prop
  | ⟨facts, rules, checks, edges, children⟩ =>
    ChecksOK (ext tbl L e ⟨facts, rules, checks, edges, children⟩) checks.toList ∧
      AllOK tbl (ext tbl L e ⟨facts, rules, checks, edges, children⟩) (e + 1) children

def AllOK (tbl : Nat → List Id) (L : Id → Option Nat) (e : Nat) : Rope Region → Prop
  | .nil => True
  | .one R => RegionOK tbl L e R
  | .app a b => AllOK tbl L e a ∧ AllOK tbl L e b

end

theorem RegionOK_iff (L : Id → Option Nat) (e : Nat) (R : Region) :
    RegionOK tbl L e R ↔ ChecksOK (ext tbl L e R) R.checks.toList ∧ AllOK tbl (ext tbl L e R) (e +
        1) R.children := by
  cases R; simp [RegionOK]

@[simp] theorem ChecksOK_append {L : Id → Option Nat} {a b : List (Id × Nat)} :
    ChecksOK L (a ++ b) ↔ ChecksOK L a ∧ ChecksOK L b := by
  simp only [ChecksOK, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

@[simp] theorem ChecksOK_nil {L : Id → Option Nat} : ChecksOK L [] := by simp [ChecksOK]

@[simp] theorem ChecksOK_singleton {L : Id → Option Nat} {c : Id × Nat} :
    ChecksOK L [c] ↔ ∃ l, L c.1 = some l ∧ l ≤ c.2 := by simp [ChecksOK]

/-- The crossing checks of the variables `ys`: each one bound at a depth `e` below `d` is
restricted at `e` or above. -/
def FvOK (L : Id → Option Nat) (env : Env) (d : Nat) (ys : List VarName) : Prop :=
  ∀ y ∈ ys, ∀ e, (env.res y).depth = some e → e < d → ∃ l, L (env.res y).id = some l ∧ l ≤ e

/-- The checks of the variables `ys` of a comparison operand: each one is restricted at the
depth of its binder or above. -/
def ReadOK (L : Id → Option Nat) (env : Env) (ys : List VarName) : Prop :=
  ∀ y ∈ ys, ∀ e, (env.res y).depth = some e → ∃ l, L (env.res y).id = some l ∧ l ≤ e

@[simp] theorem FvOK_append {L : Id → Option Nat} {env : Env} {d : Nat} {a b : List VarName} :
    FvOK L env d (a ++ b) ↔ FvOK L env d a ∧ FvOK L env d b := by
  simp only [FvOK, List.mem_append]
  exact ⟨fun h => ⟨fun y hy => h y (.inl hy), fun y hy => h y (.inr hy)⟩,
    fun h y hy => hy.elim (h.1 y) (h.2 y)⟩

@[simp] theorem ReadOK_append {L : Id → Option Nat} {env : Env} {a b : List VarName} :
    ReadOK L env (a ++ b) ↔ ReadOK L env a ∧ ReadOK L env b := by
  simp only [ReadOK, List.mem_append]
  exact ⟨fun h => ⟨fun y hy => h y (.inl hy), fun y hy => h y (.inr hy)⟩,
    fun h y hy => hy.elim (h.1 y) (h.2 y)⟩

/-- The checks of an occurrence outside a comparison operand are its crossing check. -/
theorem occ_ok (L : Id → Option Nat) (env : Env) (d : Nat) (x : VarName) :
    ChecksOK L (occChecks env d false x).toList ↔ FvOK L env d [x] := by
  unfold occChecks FvOK
  cases h : (env.res x).depth with
  | none => simp [h]
  | some e =>
    simp only [h, List.mem_singleton, forall_eq, Option.some.injEq, forall_eq']
    by_cases he : e < d
    · simp [he]
    · simp [he]

/-- The checks of an occurrence in a comparison operand: restricted at its binder's depth or
above. -/
theorem occ_read (L : Id → Option Nat) (env : Env) (d : Nat) (x : VarName)
    (hd : ∀ e, (env.res x).depth = some e → e ≤ d) :
    ChecksOK L (occChecks env d true x).toList ↔ ReadOK L env [x] := by
  unfold occChecks ReadOK
  cases h : (env.res x).depth with
  | none => simp [h]
  | some e =>
    have := hd e h
    simp only [h, List.mem_singleton, forall_eq, Option.some.injEq, forall_eq']
    by_cases he : e < d
    · simp [he]
    · have : e = d := by omega
      subst this; simp

/-- Hidden binders resolve to themselves, never checked. -/
theorem hide_res (dom : List Binder) : ∀ (env : Env) (z : VarName),
    (hide env dom).res z = if z ∈ dom.map (·.name) then ⟨.free "", none⟩ else env.res z := by
  induction dom with
  | nil => intro env z; simp [hide]
  | cons b dom ih =>
    intro env z
    simp only [hide, ih, Env.res_insert, List.map_cons, List.mem_cons]
    by_cases h1 : z ∈ dom.map (·.name) <;> by_cases h2 : z = b.name <;> simp [h1, h2]

/-- The crossing checks of a body, its binders dropped. -/
theorem FvOK_hidden {L : Id → Option Nat} {env env' : Env} {d : Nat} {ys : List VarName}
    {hidden : VarName → Bool} (hh : ∀ y, hidden y = true → ∀ e, (env'.res y).depth = some e → ¬ e
        < d)
    (hs : ∀ y, hidden y = false → env'.res y = env.res y) :
    FvOK L env' d ys ↔ FvOK L env d (ys.filter fun y => !hidden y) := by
  simp only [FvOK, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro h y ⟨hy, hn⟩ e he hed
    have := h y hy e (by rw [hs y hn]; exact he) hed
    rwa [hs y hn] at this
  · intro h y hy e he hed
    cases hn : hidden y
    · rw [hs y hn] at he ⊢; exact h y ⟨hy, hn⟩ e he hed
    · exact absurd hed (hh y hn e he)

mutual

/-- The checks of a term the builder does not inspect are the crossing checks of its free
variables. -/
theorem fvT_ok (L : Id → Option Nat) (d : Nat) : (t : Term) → (env : Env) →
    (ChecksOK L (fvT env d t).checks.toList ↔ FvOK L env d t.fv)
  | .var x, env => by exact occ_ok L env d x
  | .agg a, env => by simp only [fvT, Term.fv]; exact fvA_ok L d a env
  | .arith _ l r, env => by
    simp only [fvT, Term.fv, Region.app_checks, Rope.toList_cat, ChecksOK_append, FvOK_append,
        fvT_ok L d l env,
      fvT_ok L d r env]
  | .entity _, _ | .long _, _ | .decimal _, _ | .string _, _ | .bool _, _ | .context _, _
  | .scope _ _, _ | .wildcard, _ => by simp [fvT, Term.fv, FvOK, ChecksOK]

theorem fvA_ok (L : Id → Option Nat) (d : Nat) : (a : Aggregate) → (env : Env) →
    (ChecksOK L (fvA env d a).checks.toList ↔ FvOK L env d a.fv)
  | .count dom body, env | .sum _ dom body, env => by
    simp only [fvA, Aggregate.fv]
    rw [fvF_ok L d body, FvOK_hidden (env := env) (hidden := fun y => (dom.map (·.name)).contains y)
      (fun y hy => by rw [hide_res]; simp_all) (fun y hy => by rw [hide_res]; simp_all)]

theorem fvF_ok (L : Id → Option Nat) (d : Nat) : (φ : Formula) → (env : Env) →
    (ChecksOK L (fvF env d φ).checks.toList ↔ FvOK L env d φ.fv)
  | .and φ ψ, env | .since φ _ ψ, env => by
    simp only [fvF, Formula.fv, Region.app_checks, Rope.toList_cat, ChecksOK_append, FvOK_append,
        fvF_ok L d φ env,
      fvF_ok L d ψ env]
  | .not φ, env | .formerly _ φ, env | .previous _ φ, env => by
    simp only [fvF, Formula.fv]; exact fvF_ok L d φ env
  | .pred _ _ args, env => by simp only [fvF, Formula.fv]; exact fvArgs_ok L d args env
  | .cmp _ l r, env => by
    simp only [fvF, Formula.fv, Region.app_checks, Rope.toList_cat, ChecksOK_append, FvOK_append,
        fvT_ok L d l env,
      fvT_ok L d r env]
  | .exist x φ, env => by
    simp only [fvF, Formula.fv]
    rw [fvF_ok L d φ, FvOK_hidden (env := env) (hidden := fun y => y == x.name)
      (fun y hy => by rw [Env.res_insert]; simp_all) (fun y hy => by rw [Env.res_insert]; simp_all)]
    rfl
  | .tp x, env => by exact occ_ok L env d x

theorem fvArgs_ok (L : Id → Option Nat) (d : Nat) : (args : List (Path × Term)) → (env : Env) →
    (ChecksOK L (fvArgs env d args).checks.toList ↔ FvOK L env d (Formula.argsFv args))
  | [], env => by simp [fvArgs, Formula.argsFv, FvOK, ChecksOK]
  | (_, t) :: args, env => by
    simp only [fvArgs, Formula.argsFv, Region.app_checks, Rope.toList_cat, ChecksOK_append,
        FvOK_append,
      fvT_ok L d t env, fvArgs_ok L d args env]

end

/-! ## Levels -/

theorem ext_some {L : Id → Option Nat} {e : Nat} {R : Region} {i : Id} {l : Nat} (h : L i = some
    l) :
    ext tbl L e R i = some l := by simp [ext, h]

/-- The ids `ext` restricts are the region's closure. -/
theorem ext_isSome {L : Id → Option Nat} {e : Nat} {R : Region} {i : Id} :
    (ext tbl L e R i).isSome ↔ R.Cl tbl (fun j => (L j).isSome) i := by
  unfold ext
  cases h : L i with
  | some l => simp only [Option.isSome_some, true_iff]; exact .base (by simp [h])
  | none => split <;> simp_all

theorem ext_eq {L : Id → Option Nat} {e : Nat} {R : Region} {i : Id} {l : Nat} (h : ext tbl L e R
    i = some l) :
    L i = some l ∨ (L i = none ∧ l = e) := by
  unfold ext at h
  cases hL : L i with
  | some l' => simp [hL] at h; exact .inl (by rw [h])
  | none => simp only [hL] at h; split at h <;> simp_all

/-- Below the region's depth, `ext` keeps the parent's levels. -/
theorem ext_le {L : Id → Option Nat} {e : Nat} {R : Region} {i : Id} {m : Nat} (hm : m < e) :
    (∃ l, ext tbl L e R i = some l ∧ l ≤ m) ↔ (∃ l, L i = some l ∧ l ≤ m) := by
  constructor
  · rintro ⟨l, h, hl⟩
    rcases ext_eq h with h | ⟨-, rfl⟩
    · exact ⟨l, h, hl⟩
    · omega
  · rintro ⟨l, h, hl⟩; exact ⟨l, ext_some h, hl⟩

theorem ext_bound {L : Id → Option Nat} {d : Nat} {R : Region} (hL : ∀ i l, L i = some l → l ≤ d) :
    ∀ i l, ext tbl L (d + 1) R i = some l → l ≤ d + 1 := by
  intro i l h
  rcases ext_eq h with h | ⟨-, rfl⟩
  · exact Nat.le_succ_of_le (hL i l h)
  · exact Nat.le_refl _

theorem isSome_iff_le {L : Id → Option Nat} {d : Nat} (hL : ∀ i l, L i = some l → l ≤ d) {i : Id} :
    (∃ l, L i = some l ∧ l ≤ d) ↔ (L i).isSome := by
  cases h : L i with
  | none => simp
  | some l => simp [hL i l h]

theorem ext_with_checks (L : Id → Option Nat) (e : Nat) (c : Region) (cs : Rope (Id × Nat)) :
    ext tbl L e { c with checks := cs } = ext tbl L e c := rfl

theorem AllOK_of_nil {L : Id → Option Nat} {e : Nat} : ∀ {R : Rope Region}, R.toList = [] → AllOK
    tbl L e R
  | .nil, _ => trivial
  | .one _, h => by simp at h
  | .app a b, h => by
    simp only [Rope.toList_app, List.append_eq_nil_iff] at h
    exact ⟨AllOK_of_nil h.1, AllOK_of_nil h.2⟩

theorem AllOK_one {L : Id → Option Nat} {e : Nat} {R : Region} : AllOK tbl L e (.one R) ↔ RegionOK
    tbl L e R :=
  Iff.rfl

/-! ## The binders of an aggregate -/

theorem bindDom_props (e : Nat) : ∀ (dom : List Binder) (env : Env) (d k : Nat), WF env d k → e ≤
    d →
    WF (bindDom env e dom k).1 d (bindDom env e dom k).2 ∧
    (∀ z, z ∉ dom.map (·.name) → (bindDom env e dom k).1.res z = env.res z) ∧
    (∀ z, z ∈ dom.map (·.name) → ∃ j, k ≤ j ∧ j < (bindDom env e dom k).2 ∧
      (bindDom env e dom k).1.res z = ⟨.bnd j, some e⟩)
  | [], env, d, k, hwf, _ => ⟨hwf, fun _ _ => rfl, by simp⟩
  | b :: dom, env, d, k, hwf, he => by
    obtain ⟨h1, h2, h3⟩ := bindDom_props e dom _ d (k + 1) (hwf.insert b.name e he) he
    refine ⟨h1, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hz
      simp only [bindDom]; rw [h2 z hz.2, Env.res_insert, ite_eq_right hz.1]
    · simp only [bindDom]
      by_cases hz' : z ∈ dom.map (·.name)
      · obtain ⟨j, hj, hj', hr⟩ := h3 z hz'
        exact ⟨j, by omega, hj', hr⟩
      · simp only [List.map_cons, List.mem_cons] at hz
        have hzb : z = b.name := hz.resolve_right hz'
        refine ⟨k, Nat.le_refl _, ?_, ?_⟩
        · have := bindDom_k (env.insert b.name ⟨.bnd k, some e⟩) e dom (k + 1); exact this
        · rw [h2 z hz', Env.res_insert, ite_eq_left hzb]

theorem domChecks_toList (env : Env) (e : Nat) : ∀ dom : List Binder,
    (domChecks env e dom).toList = dom.map fun b => ((env.res b.name).id, e)
  | [] => rfl
  | b :: dom => by simp [domChecks, domChecks_toList env e dom]

/-! ## Splitting the closure of a conjunction -/

theorem bF_and_split (φ ψ : Formula) (env : Env) (d k : Nat) (hwf : WF env d k)
    (hg : GoodF tbl env d (.and φ ψ) k) (T : Id → Prop)
    (hT : ∀ j, k ≤ j → j < (bF env d ψ (bF env d φ k).1).1 → ¬ T (.bnd j))
    (hA : AncIn env d (Formula.and φ ψ).fv T) (S : VarName → Prop)
    (hN : ∀ z, T (env.res z).id → S z) (hφ : ∀ z, φ.Restricts S z → S z)
    (hψ : ∀ z, ψ.Restricts S z → S z) {i : Id}
    (h : ((bF env d φ k).2.app (bF env d ψ (bF env d φ k).1).2).Cl tbl T i) :
    (bF env d φ k).2.Cl tbl (fun j => T j ∨ ∃ z, S z ∧ j = (env.res z).id) i ∨
      (bF env d ψ (bF env d φ k).1).2.Cl tbl (fun j => T j ∨ ∃ z, S z ∧ j = (env.res z).id) i := by
  have hk1 := bF_k env d φ k
  have hk2 := bF_k env d ψ (bF env d φ k).1
  have ihA := bF_restricts φ env d k hwf hg.1
  have ihB := bF_restricts ψ env d (bF env d φ k).1 (hwf.mono (Nat.le_refl _) hk1) hg.2
  have pA := bF_prog φ env d k hg.1
  have pB := bF_prog ψ env d (bF env d φ k).1 hg.2
  have hAφ : AncIn env d φ.fv T := hA.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => h
  have hAψ : AncIn env d ψ.fv T := hA.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => h
  generalize bF env d φ k = A at ihA ihB pA pB hk1 hk2 hT h ⊢
  obtain ⟨k1, A⟩ := A
  generalize bF env d ψ k1 = B at ihB pB hk2 hT h ⊢
  obtain ⟨k2, B⟩ := B
  simp only at ihA ihB pA pB hk1 hk2 hT h ⊢
  let TS : Id → Prop := fun i => T i ∨ ∃ z, S z ∧ i = (env.res z).id
  have hpreS : (fun z => TS (env.res z).id) = S := pred_ext fun z =>
    ⟨by rintro (h | ⟨w, hw, he⟩); exact hN z h; exact (hwf.res_inj he) ▸ hw,
     fun h => .inr ⟨z, h, rfl⟩⟩
  have hS : ∀ z, TS (env.res z).id → S z := fun z h => congrFun hpreS z ▸ h
  have hTSA : ∀ j, k ≤ j → j < k1 → ¬ TS (.bnd j) := by
    rintro j hj hj' (h | ⟨z, -, hz⟩)
    · exact hT j hj (by omega) h
    · exact hwf.res_ne hj z hz.symm
  have hTSB : ∀ j, k1 ≤ j → j < k2 → ¬ TS (.bnd j) := by
    rintro j hj hj' (h | ⟨z, -, hz⟩)
    · exact hT j (by omega) hj' h
    · exact hwf.res_ne (by omega) z hz.symm
  have closA : ∀ z, A.Cl tbl TS (env.res z).id → S z := fun z h => by
    rcases (ihA TS hTSA (hAφ.mono (fun _ h => h) fun _ h => .inl h) z).1 h with h | h
    · exact hS z h
    · rw [hpreS] at h; exact hφ z h
  have closB : ∀ z, B.Cl tbl TS (env.res z).id → S z := fun z h => by
    rcases (ihB TS hTSB (hAψ.mono (fun _ h => h) fun _ h => .inl h) z).1 h with h | h
    · exact hS z h
    · rw [hpreS] at h; exact hψ z h
  revert h
  unfold Region.Cl
  apply Cl.least (S := fun i => A.Cl tbl TS i ∨ B.Cl tbl TS i)
  · intro i h; exact .inl (.base (.inl h))
  · intro i hi
    simp only [Region.app_facts, Rope.toList_cat, List.mem_append] at hi
    rcases hi with hi | hi
    · exact .inl (.fact hi)
    · exact .inr (.fact hi)
  · intro c ps hm hps
    simp only [Region.prog_app, List.mem_append] at hm
    rcases hm with hm | hm
    · refine .inl (.rule hm fun p hp => ?_)
      rcases hps p hp with h | h
      · exact h
      · rcases (pA.2 c ps hm).2 p hp with ⟨z, rfl⟩ | ⟨j, hj, hj', rfl⟩
        · exact .base (.inr ⟨z, closB z h, rfl⟩)
        · exfalso
          rcases Cl_own pB h with h | ⟨z, hz⟩ | ⟨j', hj1, -, hz⟩
          · exact hTSA j hj hj' h
          · exact hwf.res_ne hj z hz.symm
          · cases hz; omega
    · refine .inr (.rule hm fun p hp => ?_)
      rcases hps p hp with h | h
      · rcases (pB.2 c ps hm).2 p hp with ⟨z, rfl⟩ | ⟨j, hj, hj', rfl⟩
        · exact .base (.inr ⟨z, closA z h, rfl⟩)
        · exfalso
          rcases Cl_own pA h with h | ⟨z, hz⟩ | ⟨j', -, hj2, hz⟩
          · exact hTSB j hj hj' h
          · exact hwf.res_ne (by omega) z hz.symm
          · cases hz; omega
      · exact h

/-- A variable of a binding equality's operand, not the operand itself, is a variable of its
value side. -/
theorem valueSide_mem {l r : Term} {z : VarName} (h : eqRestricted? l r = some z) :
    (z ∈ l.fv → l ≠ .var z → z ∈ (valueSide z l r).fv) ∧
    (z ∈ r.fv → r ≠ .var z → z ∈ (valueSide z l r).fv) := by
  cases l <;> cases r <;> simp only [eqRestricted?] at h <;>
    (try split at h) <;> simp_all [valueSide, Term.fv]

/-! ## The checks decide safety -/

/-- The ids of the names `N` holds of. -/
def TN (env : Env) (N : VarName → Prop) (j : Id) : Prop := ∃ z, N z ∧ j = (env.res z).id

section
variable {env : Env} {d k : Nat} {N : VarName → Prop}

theorem TN_res (hwf : WF env d k) {z : VarName} : TN env N (env.res z).id ↔ N z :=
  ⟨fun ⟨_w, hw, he⟩ => hwf.res_inj he ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem pre_TN (hwf : WF env d k) : (fun z => TN env N (env.res z).id) = N :=
  pred_ext fun _ => TN_res hwf

theorem TN_fresh (hwf : WF env d k) : ∀ j, k ≤ j → ¬ TN env N (.bnd j) :=
  fun _j hj ⟨z, _, hz⟩ => hwf.res_ne hj z hz.symm

end

theorem OwnFv_exist {env : Env} {d k k' : Nat} {y : Binder} {V : List VarName} (hk : k + 1 ≤ k')
    {i : Id}
    (h : OwnFv (env.insert y.name ⟨.bnd k, some d⟩) (k + 1) k' V i) :
    OwnFv env k k' (V.filter (· != y.name)) i := by
  rcases h with ⟨x, hx, rfl⟩ | ⟨j, hj, hj', rfl⟩
  · rw [Env.res_insert]
    split
    · exact .inr ⟨k, Nat.le_refl _, by omega, rfl⟩
    · rename_i hne
      exact .inl ⟨x, by simp [hx, hne], rfl⟩
  · exact .inr ⟨j, by omega, hj', rfl⟩

/-- A variable the condition restricts, from the names restricted outside, is in a closed
closure. -/
theorem C_of_restricted (φ : Formula) (env : Env) (d k : Nat) (hwf : WF env d k)
    (hg : GoodF tbl env d φ k) (L : Id → Option Nat) (N : VarName → Prop)
    (hA : AncIn env d φ.fv (TN env N)) (H1 : ∀ z, N z → (L (env.res z).id).isSome)
    (H3 : ∀ i, (bF env d φ k).2.Cl tbl (fun j => (L j).isSome) i → (L i).isSome) :
    ∀ z, φ.Restricted N z → (L (env.res z).id).isSome := by
  rintro z (h | h)
  · exact H1 z h
  · have := (bF_restricts φ env d k hwf hg (TN env N) (fun j h _ => TN_fresh hwf j h) hA z).2
      (.inr (by rw [pre_TN hwf]; exact h))
    exact H3 _ (Cl.mono (fun j ⟨w, hw, he⟩ => he ▸ H1 w hw) (fun _ h => h) (fun _ h => h) this)

/-- A free variable in a least closure is restricted by the condition. -/
theorem restricted_of_C (φ : Formula) (env : Env) (d k : Nat) (hwf : WF env d k)
    (hg : GoodF tbl env d φ k) (L : Id → Option Nat) (N : VarName → Prop)
    (hA : AncIn env d φ.fv (TN env N))
    (H2 : ∀ i, (L i).isSome → OwnFv env k (bF env d φ k).1 φ.fv i → (bF env d φ k).2.Cl tbl (TN
        env N) i) :
    ∀ z ∈ φ.fv, (L (env.res z).id).isSome → φ.Restricted N z := by
  intro z hz h
  have := (bF_restricts φ env d k hwf hg (TN env N) (fun j h _ => TN_fresh hwf j h) hA z).1
    (H2 _ h (.inl ⟨z, hz, rfl⟩))
  rw [pre_TN hwf, TN_res hwf] at this
  exact this

/-- `FvOK` one depth below, under the levels of a child region, is `ReadOK`. -/
theorem FvOK_child {L : Id → Option Nat} {env : Env} {d k : Nat} (hwf : WF env d k) {R : Region}
    (ys : List VarName) : FvOK (ext tbl L (d + 1) R) env (d + 1) ys ↔ ReadOK L env ys := by
  simp only [FvOK, ReadOK]
  constructor
  · intro h y hy e he
    obtain ⟨e', he', hed⟩ := hwf.res_depth y
    rw [he] at he'; cases he'
    exact (ext_le (by omega)).1 (h y hy e he (by omega))
  · intro h y hy e he hed
    exact (ext_le hed).2 (h y hy e he)

/-- `ReadOK` is the crossing checks and the checks that each variable is restricted. -/
theorem ReadOK_iff {L : Id → Option Nat} {env : Env} {d k : Nat} (hwf : WF env d k)
    (HL : ∀ i l, L i = some l → l ≤ d) (ys : List VarName) :
    ReadOK L env ys ↔ (∀ y ∈ ys, (L (env.res y).id).isSome) ∧ FvOK L env d ys := by
  simp only [ReadOK, FvOK]
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y hy e he _ => h y hy e he⟩
    obtain ⟨e, he, hed⟩ := hwf.res_depth y
    obtain ⟨l, hl, -⟩ := h y hy e he
    simp [hl]
  · rintro ⟨h1, h2⟩ y hy e he
    obtain ⟨e', he', hed⟩ := hwf.res_depth y
    rw [he] at he'; cases he'
    by_cases hlt : e < d
    · exact h2 y hy e he hlt
    · have : e = d := by omega
      subst this
      exact (isSome_iff_le HL).2 (h1 y hy)


theorem bArgs_checks (L : Id → Option Nat) (env : Env) (d : Nat) : (args : List (Path × Term)) →
    (ChecksOK L (bArgs env d args).checks.toList ↔ FvOK L env d (Formula.argsFv args))
  | [] => by simp [bArgs, Formula.argsFv, FvOK]
  | (_, t) :: args => by
    cases t
    case var x =>
      simp only [bArgs, Region.app_checks, Rope.toList_cat, ChecksOK_append,
          Formula.argsFv,
        Term.fv, FvOK_append, occ_ok, bArgs_checks L env d args]
    all_goals
      simp only [bArgs, Region.app_checks, Rope.toList_cat, ChecksOK_append,
          Formula.argsFv,
        FvOK_append, fvT_ok, bArgs_checks L env d args]

theorem bArgs_children (env : Env) (d : Nat) : (args : List (Path × Term)) →
    (bArgs env d args).children.toList = []
  | [] => rfl
  | (_, t) :: args => by cases t <;> simp [bArgs, bArgs_children env d args, (fvT_shape env d
      _).2.2]

/-- The program of a comparison mentions names only. -/
theorem cmp_prog_names (env : Env) (d k : Nat) (op : CmpOp) (l r : Term)
    (hg : GoodF tbl env d (.cmp op l r) k) :
    ProgIn tbl (bF env d (.cmp op l r) k).2 (fun i => ∃ x, i = (env.res x).id) := by
  cases hv : ruleVar op l r with
  | none =>
    rw [bF_cmp_none hv]
    exact .of_nil (by simp [(bT_prog env d l k).1, (bT_prog env d r _).1])
      (by simp [(bT_prog env d l k).2, (bT_prog env d r _).2])
  | some x =>
    have hp := ((GoodF_cmp_some hv).1 hg).1
    rw [bF_cmp_some hv]
    refine ⟨by simp [(bT_prog _ d l _).1, (bT_prog _ d r _).1], fun c ps hm => ?_⟩
    simp only [Region.prog_app, ruleRegion_prog, bT_prog', List.append_nil, List.mem_singleton,
      Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨⟨x, rfl⟩, fun p hp' => ?_⟩
    obtain ⟨y, -, rfl, -⟩ := (hp p).1 hp'
    exact ⟨y, rfl⟩

@[simp] theorem AllOK_cat {L : Id → Option Nat} {e : Nat} {a b : Rope Region} :
    AllOK tbl L e (a.cat b) ↔ AllOK tbl L e a ∧ AllOK tbl L e b := by
  cases a <;> cases b <;> simp [Rope.cat, AllOK]

theorem ReadOK.fvOK {L : Id → Option Nat} {env : Env} {d : Nat} {ys : List VarName}
    (h : ReadOK L env ys) : FvOK L env d ys :=
  fun y hy e he _ => h y hy e he

/-! ## The checks hold only if the crossing checks do -/

mutual

/-- An operand's checks hold only if its variables are restricted at their binders' depths. -/
theorem bT_fv : (t : Term) → (env : Env) → (d k : Nat) → WF env d k → (L : Id → Option Nat) →
    ChecksOK L (bT env d t k).2.checks.toList → AllOK tbl L (d + 1) (bT env d t k).2.children →
    ReadOK L env t.fv
  | .var x, env, d, k, hwf, L, hc, _ => by
    simp only [bT, Term.fv] at hc ⊢
    exact (occ_read L env d x (fun e he => by
      obtain ⟨e', he', h⟩ := hwf.res_depth x; rw [he] at he'; cases he'; exact h)).1 hc
  | .entity _, _, _, _, _, _, _, _ | .long _, _, _, _, _, _, _, _
  | .decimal _, _, _, _, _, _, _, _ | .string _, _, _, _, _, _, _, _
  | .bool _, _, _, _, _, _, _, _ | .context _, _, _, _, _, _, _, _
  | .scope _ _, _, _, _, _, _, _, _ | .wildcard, _, _, _, _, _, _, _ => by
    simp [Term.fv, ReadOK]
  | .arith _ l r, env, d, k, hwf, L, hc, ha => by
    have hk1 := bT_k env d l k
    simp only [bT, Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append,
      AllOK_cat] at hc ha
    simp only [Term.fv, ReadOK_append]
    exact ⟨bT_fv l env d k hwf L hc.1 ha.1,
      bT_fv r env d _ (hwf.mono (Nat.le_refl _) hk1) L hc.2 ha.2⟩
  | .agg (.count dom body), env, d, k, hwf, L, _, ha
  | .agg (.sum _ dom body), env, d, k, hwf, L, _, ha => by
    obtain ⟨hwf', hout, hin⟩ := bindDom_props (d + 1) dom env (d + 1) k
      (hwf.mono (Nat.le_succ d) (Nat.le_refl k)) (Nat.le_refl _)
    simp only [bT, bA, AllOK, RegionOK_iff, ext_with_checks, Rope.toList_app, ChecksOK_append] at ha
    have := bF_fv body _ (d + 1) _ hwf' _ ha.1.1 ha.2
    rw [FvOK_hidden (env := env) (hidden := fun z => (dom.map (·.name)).contains z)
      (fun z hz e he hlt => by
        obtain ⟨j0, -, -, hr⟩ := hin z (by simpa using hz)
        rw [hr] at he; cases he; omega)
      (fun z hz => hout z (by simpa using hz)), FvOK_child hwf] at this
    simpa [Term.fv, Aggregate.fv] using this

theorem bF_fv : (φ : Formula) → (env : Env) → (d k : Nat) → WF env d k → (L : Id → Option Nat) →
    ChecksOK L (bF env d φ k).2.checks.toList → AllOK tbl L (d + 1) (bF env d φ k).2.children →
    FvOK L env d φ.fv
  | .and φ ψ, env, d, k, hwf, L, hc, ha => by
    have hk1 := bF_k env d φ k
    rw [bF_and] at hc ha
    simp only [Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append,
      AllOK_cat] at hc ha
    simp only [Formula.fv, FvOK_append]
    exact ⟨bF_fv φ env d k hwf L hc.1 ha.1,
      bF_fv ψ env d _ (hwf.mono (Nat.le_refl _) hk1) L hc.2 ha.2⟩
  | .not φ, env, d, k, hwf, L, _, ha => by
    rw [bF_not] at ha
    simp only [AllOK, RegionOK_iff] at ha
    have := bF_fv φ env (d + 1) k (hwf.mono (Nat.le_succ d) (Nat.le_refl k)) _ ha.1 ha.2
    rw [FvOK_child hwf] at this
    exact this.fvOK
  | .formerly _ φ, env, d, k, hwf, L, hc, ha | .previous _ φ, env, d, k, hwf, L, hc, ha =>
    bF_fv φ env d k hwf L hc ha
  | .since φ _ ψ, env, d, k, hwf, L, hc, ha => by
    have hk1 := bF_k env d ψ k
    rw [bF_since] at hc ha
    simp only [Region.app_checks, Region.app_children, Rope.toList_cat, Rope.toList_nil,
      List.append_nil, AllOK_cat, AllOK, RegionOK_iff] at hc ha
    have hφ := bF_fv φ env (d + 1) _ (hwf.mono (Nat.le_succ d) hk1) _ ha.2.1 ha.2.2
    rw [FvOK_child hwf] at hφ
    simp only [Formula.fv, FvOK_append]
    exact ⟨hφ.fvOK, bF_fv ψ env d k hwf L hc ha.1⟩
  | .pred _ _ args, env, d, k, _, L, hc, _ => by
    rw [bF_pred] at hc
    exact (bArgs_checks L env d args).1 hc
  | .tp x, env, d, k, _, L, hc, _ => by
    rw [bF_tp] at hc
    exact (occ_ok L env d x).1 hc
  | .cmp op l r, env, d, k, hwf, L, hc, ha => by
    simp only [Formula.fv, FvOK_append]
    cases hv : ruleVar op l r with
    | none =>
      have hk1 := bT_k env d l k
      rw [bF_cmp_none hv] at hc ha
      simp only [Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append,
        AllOK_cat] at hc ha
      exact ⟨(bT_fv l env d k hwf L hc.1 ha.1).fvOK,
        (bT_fv r env d _ (hwf.mono (Nat.le_refl _) hk1) L hc.2 ha.2).fvOK⟩
    | some x =>
      have hk := bF_cmp_k (env := env) (d := d) (k := k) hv
      rw [bF_cmp_some hv] at hc ha
      simp only [Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append,
        AllOK_cat] at hc ha
      have h1 := bT_fv l _ d _ ((hwf.mono (Nat.le_refl _) (Nat.le_succ k)).envL k x l) L hc.1.2
          ha.1.2
      have h2 := bT_fv r _ d _ ((hwf.mono (Nat.le_refl _) (by omega)).envR k x l) L hc.2 ha.2
      simp only [ReadOK, envL_res, envR_res] at h1 h2
      exact ⟨ReadOK.fvOK h1, ReadOK.fvOK h2⟩
  | .exist y φ, env, d, k, hwf, L, hc, ha => by
    rw [bF_exist] at hc ha
    simp only [Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append,
      AllOK_cat] at hc ha
    have := bF_fv φ _ d (k + 1) (hwf.insert y.name d (Nat.le_refl d)) L hc.1 ha.1
    rw [FvOK_hidden (env := env) (hidden := fun z => z == y.name)
      (fun z hz e he hlt => by
        simp at hz; subst hz; rw [Env.res_insert, ite_eq_left rfl] at he; cases he; omega)
      (fun z hz => by rw [Env.res_insert, ite_eq_right (by simpa using hz)])] at this
    exact this

end

/-- The child region's hypotheses, from the parent's. -/
theorem child_hyps {L : Id → Option Nat} {d : Nat} {c : Region} {P : Id → Prop} {T : Id → Prop}
    (hP : ProgIn tbl c P) (hCT : ∀ j, (L j).isSome → P j → T j) :
    (∀ i, (ext tbl L (d + 1) c i).isSome → P i → c.Cl tbl T i) ∧
    (∀ i, c.Cl tbl (fun j => (ext tbl L (d + 1) c j).isSome) i → (ext tbl L (d + 1) c i).isSome)
        := by
  constructor
  · intro i hi hp
    have := Cl_restrict hP (ext_isSome.1 hi) hp
    exact Cl.mono (fun j ⟨h1, h2⟩ => hCT j h1 h2) (fun _ h => h) (fun _ h => h) this
  · intro i h
    exact ext_isSome.2 (Cl.idem (Cl.mono (fun j hj => ext_isSome.1 hj) (fun _ h => h) (fun _ h =>
        h) h))

mutual

theorem bT_safe : (t : Term) → (env : Env) → (d k : Nat) → WF env d k → GoodT tbl env d t k →
    (L : Id → Option Nat) → (N : VarName → Prop) → (∀ i l, L i = some l → l ≤ d) →
    (∀ z, N z → (L (env.res z).id).isSome) →
    (∀ z ∈ t.fv, (L (env.res z).id).isSome → N z ∨ t = .var z) →
    (∀ j, k ≤ j → j < (bT env d t k).1 → L (.bnd j) = none) →
    ((ChecksOK L (bT env d t k).2.checks.toList ∧ AllOK tbl L (d + 1) (bT env d t k).2.children) ↔
      t.Safe N ∧ ReadOK L env t.fv)
  | .var x, env, d, k, hwf, _, L, N, _, _, _, _ => by
    simp only [bT, occ, Term.Safe, Term.fv, true_and]
    rw [occ_read L env d x (fun e he => by
      obtain ⟨e', he', h⟩ := hwf.res_depth x; rw [he] at he'; cases he'; exact h)]
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  | .entity _, _, _, _, _, _, _, _, _, _, _, _ | .long _, _, _, _, _, _, _, _, _, _, _, _
  | .decimal _, _, _, _, _, _, _, _, _, _, _, _ | .string _, _, _, _, _, _, _, _, _, _, _, _
  | .bool _, _, _, _, _, _, _, _, _, _, _, _ | .context _, _, _, _, _, _, _, _, _, _, _, _
  | .scope _ _, _, _, _, _, _, _, _, _, _, _, _ | .wildcard, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [bT, Term.Safe, Term.fv, ReadOK, AllOK, ChecksOK]
  | .arith _ l r, env, d, k, hwf, hg, L, N, HL, H1, H2, Hf => by
    have hk1 := bT_k env d l k
    have hk2 := bT_k env d r (bT env d l k).1
    have il := bT_safe l env d k hwf hg.1 L N HL H1
      (fun z hz h => .inl ((H2 z (by simp [Term.fv, hz]) h).resolve_right (by simp)))
      (fun j h1 h2 => Hf j h1 (by simp only [bT]; omega))
    have ir := bT_safe r env d _ (hwf.mono (Nat.le_refl _) hk1) hg.2 L N HL H1
      (fun z hz h => .inl ((H2 z (by simp [Term.fv, hz]) h).resolve_right (by simp)))
      (fun j h1 h2 => Hf j (by omega) (by simp only [bT]; exact h2))
    simp only [bT, Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append,
      AllOK_cat, Term.Safe, Term.fv, ReadOK_append]
    constructor
    · rintro ⟨⟨a1, b1⟩, a2, b2⟩
      obtain ⟨c1, c2⟩ := il.1 ⟨a1, a2⟩
      obtain ⟨d1, d2⟩ := ir.1 ⟨b1, b2⟩
      exact ⟨⟨c1, d1⟩, c2, d2⟩
    · rintro ⟨⟨c1, d1⟩, c2, d2⟩
      obtain ⟨a1, a2⟩ := il.2 ⟨c1, c2⟩
      obtain ⟨b1, b2⟩ := ir.2 ⟨d1, d2⟩
      exact ⟨⟨a1, b1⟩, a2, b2⟩
  | .agg (.count dom body), env, d, k, hwf, hg, L, N, HL, H1, H2, Hf
  | .agg (.sum _ dom body), env, d, k, hwf, hg, L, N, HL, H1, H2, Hf => by
    obtain ⟨hwf', hout, hin⟩ := bindDom_props (d + 1) dom env (d + 1) k
      (hwf.mono (Nat.le_succ d) (Nat.le_refl k)) (Nat.le_refl _)
    have hk1 := bindDom_k env (d + 1) dom k
    have hk' := bF_k (bindDom env (d + 1) dom k).1 (d + 1) body (bindDom env (d + 1) dom k).2
    simp only [GoodT, GoodA] at hg
    simp only [bT, bA] at Hf ⊢
    simp only [Term.fv, Aggregate.fv] at H2
    generalize hE : bindDom env (d + 1) dom k = E at hwf' hout hin hk1 hk' Hf hg ⊢
    obtain ⟨env', k1⟩ := E
    simp only at hwf' hout hin hk1 hk' Hf hg ⊢
    let N' : VarName → Prop := fun z => z ∉ dom.map (·.name) ∧ N z
    have H1' : ∀ z, N' z → (ext tbl L (d + 1) (bF env' (d + 1) body k1).2 (env'.res z).id).isSome :=
      fun z ⟨hz, hn⟩ => ext_isSome.2 (.base (by rw [hout z hz]; exact H1 z hn))
    have hnone : ∀ j, k ≤ j → j < (bF env' (d + 1) body k1).1 → ¬ (L (.bnd j)).isSome :=
      fun j h1 h2 h => by rw [Hf j h1 h2] at h; cases h
    have hN : ∀ j, (L j).isSome → OwnFv env' k1 (bF env' (d + 1) body k1).1 body.fv j → TN env' N'
        j := by
      rintro j hc (⟨z, hz, rfl⟩ | ⟨j, hj, hj', rfl⟩)
      · by_cases hzd : z ∈ dom.map (·.name)
        · exfalso
          obtain ⟨j0, hj0, hj0', he⟩ := hin z hzd
          rw [he] at hc
          exact hnone j0 hj0 (by omega) hc
        · rw [hout z hzd] at hc
          have := (H2 z (List.mem_filter.2 ⟨hz, by simpa using hzd⟩) hc).resolve_right (by simp)
          exact ⟨z, ⟨hzd, this⟩, rfl⟩
      · exact absurd hc (hnone j (by omega) hj')
    obtain ⟨H2', H3'⟩ := child_hyps (d := d) (L := L) (bF_progFv body env' (d + 1) k1 hg) hN
    have hfv : FvOK (ext tbl L (d + 1) (bF env' (d + 1) body k1).2) env' (d + 1) body.fv ↔
        ReadOK L env (body.fv.filter fun x => !(dom.map (·.name)).contains x) := by
      rw [FvOK_hidden (env := env) (hidden := fun z => (dom.map (·.name)).contains z)
        (fun z hz e he hlt => by
          obtain ⟨j0, -, -, hr⟩ := hin z (by simpa using hz)
          rw [hr] at he; cases he; omega)
        (fun z hz => hout z (by simpa using hz)), FvOK_child hwf]
    -- The aggregate's free variables are restricted only if they are in `N`.
    have hall : ReadOK L env (body.fv.filter fun x => !(dom.map (·.name)).contains x) →
        ∀ z ∈ body.fv.filter (fun x => !(dom.map (·.name)).contains x), N z := by
      intro h z hz
      obtain ⟨e, he, -⟩ := hwf.res_depth z
      obtain ⟨l, hl, -⟩ := h z hz e he
      exact (H2 z hz (by simp [hl])).resolve_right (by simp)
    have HN' (h : ∀ z ∈ body.fv.filter (fun x => !(dom.map (·.name)).contains x), N z) :
        AncIn env' (d + 1) body.fv (TN env' N') := by
      intro z hz e he hlt
      have hzd : z ∉ dom.map (·.name) := fun hm => by
        obtain ⟨j0, -, -, hr⟩ := hin z hm
        rw [hr] at he; cases he; omega
      exact ⟨z, ⟨hzd, h z (List.mem_filter.2 ⟨hz, by simpa using hzd⟩)⟩, rfl⟩
    have ih (h : ∀ z ∈ body.fv.filter (fun x => !(dom.map (·.name)).contains x), N z) :=
      bF_safe body env' (d + 1) k1 hwf' hg _ N' (HN' h) (ext_bound HL) H1' H2' H3'
    have hdom (h : ∀ z ∈ body.fv.filter (fun x => !(dom.map (·.name)).contains x), N z) :
        ∀ b ∈ dom, ((ext tbl L (d + 1) (bF env' (d + 1) body k1).2 (env'.res b.name).id).isSome ↔
          body.Restricts N' b.name) := by
      intro b hb
      have hbd : b.name ∈ dom.map (·.name) := List.mem_map_of_mem hb
      have hr := bF_restricts body env' (d + 1) k1 hwf' hg (TN env' N') (fun j h _ => TN_fresh
          hwf' j h)
        (HN' h) b.name
      rw [pre_TN hwf', TN_res hwf'] at hr
      simp only [N', hbd, not_true_eq_false, false_and, false_or] at hr
      constructor
      · intro h
        have hcl := ext_isSome.1 h
        obtain ⟨j0, hj0, hj0', he⟩ := hin b.name hbd
        have hfv : b.name ∈ body.fv := by
          rcases Cl_own (bF_progFv body env' (d + 1) k1 hg) hcl with h | ⟨x, hx, hxe⟩ | ⟨j, hj, -,
              hje⟩
          · rw [he] at h; exact absurd h (hnone j0 hj0 (by omega))
          · exact (hwf'.res_inj hxe) ▸ hx
          · rw [he] at hje; cases hje; omega
        exact hr.1 (H2' _ h (.inl ⟨b.name, hfv, rfl⟩))
      · intro h
        exact H3' _ (Cl.mono (fun j ⟨w, hw, he⟩ => he ▸ H1' w hw) (fun _ h => h) (fun _ h => h)
            (hr.2 h))
    simp only [Rope.toList_nil, ChecksOK_nil, true_and, AllOK_one, RegionOK_iff, ext_with_checks,
      Rope.toList_app, ChecksOK_append, domChecks_toList, Term.Safe, Aggregate.Safe, Term.fv,
      Aggregate.fv]
    rw [← hfv]
    have hd (h : ∀ z ∈ body.fv.filter (fun x => !(dom.map (·.name)).contains x), N z) :
        ChecksOK (ext tbl L (d + 1) (bF env' (d + 1) body k1).2)
          (dom.map fun b => ((env'.res b.name).id, d + 1)) ↔ ∀ b ∈ dom, body.Restricts N' b.name
              := by
      simp only [ChecksOK, List.mem_map]
      constructor
      · intro h' b hb
        obtain ⟨l, hl, hle⟩ := h' _ ⟨b, hb, rfl⟩
        exact (hdom h b hb).1 (by simp [hl])
      · rintro h' _ ⟨b, hb, rfl⟩
        exact (isSome_iff_le (ext_bound HL)).2 ((hdom h b hb).2 (h' b hb))
    constructor
    · rintro ⟨⟨hc, hb⟩, ha⟩
      have h := hall (hfv.1 (bF_fv body env' (d + 1) k1 hwf' _ hc ha))
      obtain ⟨hs, hf⟩ := (ih h).1 ⟨hc, ha⟩
      exact ⟨⟨(hd h).1 hb, hs⟩, hf⟩
    · rintro ⟨⟨hb, hs⟩, hf⟩
      have h := hall (hfv.1 hf)
      obtain ⟨hc, ha⟩ := (ih h).2 ⟨hs, hf⟩
      exact ⟨⟨hc, (hd h).2 hb⟩, ha⟩

theorem bF_safe : (φ : Formula) → (env : Env) → (d k : Nat) → WF env d k → GoodF tbl env d φ k →
    (L : Id → Option Nat) → (N : VarName → Prop) → AncIn env d φ.fv (TN env N) →
    (∀ i l, L i = some l → l ≤ d) →
    (∀ z, N z → (L (env.res z).id).isSome) →
    (∀ i, (L i).isSome → OwnFv env k (bF env d φ k).1 φ.fv i → (bF env d φ k).2.Cl tbl (TN env N)
        i) →
    (∀ i, (bF env d φ k).2.Cl tbl (fun j => (L j).isSome) i → (L i).isSome) →
    ((ChecksOK L (bF env d φ k).2.checks.toList ∧ AllOK tbl L (d + 1) (bF env d φ k).2.children) ↔
      φ.Safe N ∧ FvOK L env d φ.fv)
  | .pred _ _ args, env, d, k, _, _, L, N, _, _, _, _, _ => by
    rw [bF_pred]
    simp only [Formula.Safe, Formula.fv, true_and, bArgs_checks, AllOK_of_nil (bArgs_children env
        d args),
      and_true]
  | .tp x, env, d, k, _, _, L, N, _, _, _, _, _ => by
    rw [bF_tp]
    simp only [Formula.Safe, Formula.fv, true_and]
    rw [occ_ok]
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  | .formerly _ φ, env, d, k, hwf, hg, L, N, HN, HL, H1, H2, H3 =>
    bF_safe φ env d k hwf hg L N HN HL H1 H2 H3
  | .previous _ φ, env, d, k, hwf, hg, L, N, HN, HL, H1, H2, H3 =>
    bF_safe φ env d k hwf hg L N HN HL H1 H2 H3
  | .not φ, env, d, k, hwf, hg, L, N, HN, HL, H1, H2, H3 => by
    rw [bF_not] at H2 H3 ⊢
    simp only [Formula.fv] at H2
    have hwf' : WF env (d + 1) k := hwf.mono (Nat.le_succ d) (Nat.le_refl k)
    have hN : ∀ j, (L j).isSome → OwnFv env k (bF env (d + 1) φ k).1 φ.fv j → TN env N j :=
      fun j hc ho => (Cl_of_nil rfl rfl).1 (H2 j hc ho)
    obtain ⟨H2', H3'⟩ := child_hyps (d := d) (L := L) (bF_progFv φ env (d + 1) k hg) hN
    have key : ∀ y ∈ φ.fv, (L (env.res y).id).isSome ↔ N y := fun y hy =>
      ⟨fun h => (TN_res hwf).1 (hN _ h (.inl ⟨y, hy, rfl⟩)), H1 y⟩
    have ih (h : ∀ y ∈ φ.fv, N y) := bF_safe φ env (d + 1) k hwf' hg _ N
      (fun y hy _ _ _ => ⟨y, h y hy, rfl⟩) (ext_bound HL) (fun z hz => ext_isSome.2 (.base (H1 z
          hz)))
      H2' H3'
    simp only [Rope.toList_nil, ChecksOK_nil, true_and, AllOK_one, RegionOK_iff, Formula.Safe,
      Formula.fv]
    -- The operand's free variables must be restricted here, for both sides.
    have hall : ChecksOK (ext tbl L (d + 1) (bF env (d + 1) φ k).2) (bF env (d + 1) φ
        k).2.checks.toList →
        AllOK tbl (ext tbl L (d + 1) (bF env (d + 1) φ k).2) (d + 1 + 1) (bF env (d + 1) φ
            k).2.children →
        ∀ y ∈ φ.fv, N y := by
      intro hc ha y hy
      have := (FvOK_child hwf φ.fv).1 (bF_fv φ env (d + 1) k hwf' _ hc ha)
      obtain ⟨e, he, -⟩ := hwf.res_depth y
      obtain ⟨l, hl, -⟩ := this y hy e he
      exact (key y hy).1 (by simp [hl])
    constructor
    · rintro ⟨hc, ha⟩
      have h := hall hc ha
      have := (ih h).1 ⟨hc, ha⟩
      rw [FvOK_child hwf, ReadOK_iff hwf HL] at this
      exact ⟨⟨h, this.1⟩, this.2.2⟩
    · rintro ⟨⟨hn, hs⟩, hf⟩
      refine (ih hn).2 ⟨hs, ?_⟩
      rw [FvOK_child hwf, ReadOK_iff hwf HL]
      exact ⟨fun y hy => (key y hy).2 (hn y hy), hf⟩
  | .since φ _ ψ, env, d, k, hwf, hg, L, N, HN, HL, H1, H2, H3 => by
    have HNψ : AncIn env d ψ.fv (TN env N) := HN.mono (fun y hy => by simp [Formula.fv, hy]) fun _
        h => h
    have hk1 := bF_k env d ψ k
    have hk2 := bF_k env (d + 1) φ (bF env d ψ k).1
    rw [bF_since] at H2 H3 ⊢
    simp only [Formula.fv] at H2
    have H2ψ : ∀ i, (L i).isSome → OwnFv env k (bF env d ψ k).1 ψ.fv i →
        (bF env d ψ k).2.Cl tbl (TN env N) i := fun i hi ho =>
      (Cl_app_nil rfl rfl).1 (H2 i hi (ho.mono (Nat.le_refl _) hk2 (fun x hx => by simp [hx])))
    have H3ψ : ∀ i, (bF env d ψ k).2.Cl tbl (fun j => (L j).isSome) i → (L i).isSome :=
      fun i h => H3 i ((Cl_app_nil rfl rfl).2 h)
    have ihψ := bF_safe ψ env d k hwf hg.1 L N HNψ HL H1 H2ψ H3ψ
    -- A variable of `φ` restricted at this depth is restricted by the anchor.
    have hR : ∀ z ∈ φ.fv, (L (env.res z).id).isSome → ψ.Restricted N z := by
      intro z hz h
      have := (Cl_app_nil rfl rfl).1 (H2 _ h (.inl ⟨z, by simp [hz], rfl⟩))
      have := (bF_restricts ψ env d k hwf hg.1 (TN env N) (fun j h _ => TN_fresh hwf j h) HNψ z).1
          this
      rwa [pre_TN hwf, TN_res hwf] at this
    have hC : ∀ z, ψ.Restricted N z → (L (env.res z).id).isSome :=
      C_of_restricted ψ env d k hwf hg.1 L N HNψ H1 H3ψ
    have hN : ∀ j, (L j).isSome → OwnFv env (bF env d ψ k).1 (bF env (d + 1) φ (bF env d ψ k).1).1
        φ.fv j →
        TN env (ψ.Restricted N) j := by
      rintro j hc (⟨z, hz, rfl⟩ | ⟨j', hj, hj', rfl⟩)
      · exact ⟨z, hR z hz hc, rfl⟩
      · exfalso
        have := (Cl_app_nil rfl rfl).1 (H2 _ hc (.inr ⟨j', by omega, hj', rfl⟩))
        rcases Cl_own (bF_prog ψ env d k hg.1) this with h | ⟨x, hx⟩ | ⟨j'', -, hj'', he⟩
        · exact TN_fresh hwf j' (by omega) h
        · exact hwf.res_ne (by omega) x hx.symm
        · cases he; omega
    obtain ⟨H2', H3'⟩ := child_hyps (d := d) (L := L) (bF_progFv φ env (d + 1) (bF env d ψ k).1
        hg.2) hN
    have hwf1 : WF env (d + 1) (bF env d ψ k).1 := hwf.mono (Nat.le_succ d) hk1
    have ihφ (h : ∀ y ∈ φ.fv, ψ.Restricted N y) := bF_safe φ env (d + 1) _ hwf1 hg.2 _
        (ψ.Restricted N)
      (fun y hy _ _ _ => ⟨y, h y hy, rfl⟩) (ext_bound HL) (fun z hz => ext_isSome.2 (.base (hC z
          hz)))
      H2' H3'
    simp only [Region.app_checks, Region.app_children, Rope.toList_cat, Rope.toList_nil,
      List.append_nil, AllOK_cat, AllOK, RegionOK_iff, Formula.Safe, Formula.fv, FvOK_append]
    constructor
    · rintro ⟨hcψ, hψc, hcφ, hφc⟩
      have hr := (FvOK_child hwf φ.fv).1 (bF_fv φ env (d + 1) _ hwf1 _ hcφ hφc)
      have h : ∀ y ∈ φ.fv, ψ.Restricted N y := fun y hy => by
        obtain ⟨e, he, -⟩ := hwf.res_depth y
        obtain ⟨l, hl, -⟩ := hr y hy e he
        exact hR y hy (by simp [hl])
      obtain ⟨hsψ, hfψ⟩ := ihψ.1 ⟨hcψ, hψc⟩
      obtain ⟨hsφ, hfφ⟩ := (ihφ h).1 ⟨hcφ, hφc⟩
      rw [FvOK_child hwf, ReadOK_iff hwf HL] at hfφ
      exact ⟨⟨hsψ, h, hsφ⟩, hfφ.2, hfψ⟩
    · rintro ⟨⟨hsψ, hr, hsφ⟩, hfφ, hfψ⟩
      obtain ⟨hcψ, hψc⟩ := ihψ.2 ⟨hsψ, hfψ⟩
      obtain ⟨hcφ, hφc⟩ := (ihφ hr).2 ⟨hsφ, by
        rw [FvOK_child hwf, ReadOK_iff hwf HL]; exact ⟨fun y hy => hC y (hr y hy), hfφ⟩⟩
      exact ⟨hcψ, hψc, hcφ, hφc⟩
  | .cmp op l r, env, d, k, hwf, hg, L, N, HN, HL, H1, H2, H3 => by
    have key : ∀ y ∈ (Formula.cmp op l r).fv,
        (L (env.res y).id).isSome ↔ (Formula.cmp op l r).Restricted N y := fun y hy =>
      ⟨restricted_of_C (.cmp op l r) env d k hwf hg L N HN H2 y hy,
        C_of_restricted (.cmp op l r) env d k hwf hg L N HN H1 H3 y⟩
    have hfresh : ∀ j, k ≤ j → j < (bF env d (.cmp op l r) k).1 → L (.bnd j) = none := by
      intro j hj hj'
      cases hL : L (.bnd j) with
      | none => rfl
      | some v =>
        exfalso
        have := H2 _ (by simp [hL]) (.inr ⟨j, hj, hj', rfl⟩)
        rcases Cl_own (cmp_prog_names env d k op l r hg) this with h | ⟨x, hx⟩
        · exact TN_fresh hwf j hj h
        · exact hwf.res_ne hj x hx.symm
    have hside : ∀ (t : Term), (∀ z ∈ t.fv, z ∈ l.fv ++ r.fv) →
        (∀ z ∈ t.fv, t ≠ .var z → (Formula.cmp op l r).Restricts N z → z ∈ l.fv ++ r.fv → N z) →
        ∀ z ∈ t.fv, (L (env.res z).id).isSome → N z ∨ t = .var z := by
      intro t hsub hres z hz h
      rcases (key z (by simpa [Formula.fv] using hsub z hz)).1 h with h | h
      · exact .inl h
      · by_cases ht : t = .var z
        · exact .inr ht
        · exact .inl (hres z hz ht h (hsub z hz))
    have hres : ∀ (t : Term), (t = l ∨ t = r) →
        ∀ z ∈ t.fv, t ≠ .var z → (Formula.cmp op l r).Restricts N z → z ∈ l.fv ++ r.fv → N z := by
      intro t ht z hz hne h _
      cases op <;> simp only [Formula.Restricts] at h
      obtain ⟨he, hall⟩ := h
      rcases ht with rfl | rfl
      · exact hall z ((valueSide_mem he).1 hz hne)
      · exact hall z ((valueSide_mem he).2 hz hne)
    have hsl := hside l (fun z hz => by simp [hz]) (hres l (.inl rfl))
    have hsr := hside r (fun z hz => by simp [hz]) (hres r (.inr rfl))
    -- The two operands' checks are the comparison's, whatever their environments.
    have assemble : ∀ (Cl Cr : Prop), (Cl ↔ l.Safe N ∧ ReadOK L env l.fv) →
        (Cr ↔ r.Safe N ∧ ReadOK L env r.fv) →
        ((Cl ∧ Cr) ↔ ((∀ y ∈ l.fv ++ r.fv, (Formula.cmp op l r).Restricted N y) ∧ l.Safe N ∧
            r.Safe N) ∧
          FvOK L env d l.fv ∧ FvOK L env d r.fv) := by
      intro Cl Cr il ir
      simp only [Formula.fv] at key
      constructor
      · rintro ⟨hl, hr⟩
        obtain ⟨sl, rl⟩ := il.1 hl
        obtain ⟨sr, rr⟩ := ir.1 hr
        rw [ReadOK_iff hwf HL] at rl rr
        refine ⟨⟨fun y hy => (key y hy).1 ?_, sl, sr⟩, rl.2, rr.2⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact rl.1 y hy
        · exact rr.1 y hy
      · rintro ⟨⟨hr, sl, sr⟩, fl, fr⟩
        exact ⟨il.2 ⟨sl, (ReadOK_iff hwf HL _).2
          ⟨fun y hy => (key y (List.mem_append_left _ hy)).2 (hr y (List.mem_append_left _ hy)),
              fl⟩⟩,
          ir.2 ⟨sr, (ReadOK_iff hwf HL _).2
          ⟨fun y hy => (key y (List.mem_append_right _ hy)).2 (hr y (List.mem_append_right _ hy)),
              fr⟩⟩⟩
    simp only [Formula.Safe, Formula.fv, FvOK_append]
    cases hv : ruleVar op l r with
    | none =>
      have hg' := (GoodF_cmp_none hv).1 hg
      have hk1 := bT_k env d l k
      have hk2 := bT_k env d r (bT env d l k).1
      have il := bT_safe l env d k hwf hg'.1 L N HL H1 hsl
        (fun j h1 h2 => hfresh j h1 (by rw [bF_cmp_none hv]; simp only; omega))
      have ir := bT_safe r env d _ (hwf.mono (Nat.le_refl _) hk1) hg'.2 L N HL H1 hsr
        (fun j h1 h2 => hfresh j (by omega) (by rw [bF_cmp_none hv]; exact h2))
      rw [bF_cmp_none hv]
      simp only [Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append,
          AllOK_cat]
      rw [← assemble _ _ il ir]
      exact ⟨fun ⟨⟨a, b⟩, c, e⟩ => ⟨⟨a, c⟩, b, e⟩, fun ⟨⟨a, c⟩, b, e⟩ => ⟨⟨a, b⟩, c, e⟩⟩
    | some x =>
      have hg' := ((GoodF_cmp_some hv).1 hg).2
      have hk := bF_cmp_k (env := env) (d := d) (k := k) hv
      have hk2 := bT_k (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1
      have il := bT_safe l (envL env d k x l) d (k + 1)
        ((hwf.mono (Nat.le_refl _) (Nat.le_succ k)).envL k x l) hg'.1 L N HL (by simpa using H1)
        (by simpa using hsl)
        (fun j h1 h2 => hfresh j (by omega) (by rw [bF_cmp_some hv]; simp only; omega))
      have ir := bT_safe r (envR env d k x l) d _
        ((hwf.mono (Nat.le_refl _) (by omega)).envR k x l) hg'.2 L N HL (by simpa using H1)
        (by simpa using hsr)
        (fun j h1 h2 => hfresh j (by omega) (by rw [bF_cmp_some hv]; exact h2))
      simp only [ReadOK, envL_res, envR_res] at il ir
      rw [bF_cmp_some hv]
      simp only [Region.app_checks, Region.app_children, Rope.toList_cat, Rope.toList_nil,
        List.nil_append, ChecksOK_append, true_and, AllOK_cat, AllOK]
      rw [← assemble _ _ il ir]
      exact ⟨fun ⟨⟨a, b⟩, c, e⟩ => ⟨⟨a, c⟩, b, e⟩, fun ⟨⟨a, c⟩, b, e⟩ => ⟨⟨a, b⟩, c, e⟩⟩
  | .exist y φ, env, d, k, hwf, hg, L, N, HN, HL, H1, H2, H3 => by
    have hk := bF_k (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)
    have hwf' : WF (env.insert y.name ⟨.bnd k, some d⟩) d (k + 1) := hwf.insert y.name d
        (Nat.le_refl d)
    rw [bF_exist] at H2 H3 ⊢
    simp only [Formula.fv] at H2
    -- The names of the body, `y` the binder's.
    let N' : VarName → Prop := fun z => z ≠ y.name ∧ N z
    have hres' : ∀ z, z ≠ y.name → (env.insert y.name ⟨.bnd k, some d⟩).res z = env.res z :=
      fun z hz => by rw [Env.res_insert, ite_eq_right hz]
    have hy' : (env.insert y.name ⟨.bnd k, some d⟩).res y.name = ⟨.bnd k, some d⟩ := by
      rw [Env.res_insert, ite_eq_left rfl]
    have H1' : ∀ z, N' z → (L ((env.insert y.name ⟨.bnd k, some d⟩).res z).id).isSome :=
      fun z ⟨hne, hz⟩ => by rw [hres' z hne]; exact H1 z hz
    -- An id of the body's own program is not `y`'s outer id.
    have hown : ∀ {P : Id → Prop} j, TN env N j →
        (P j → (∃ x, j = ((env.insert y.name ⟨.bnd k, some d⟩).res x).id) ∨ ∃ j', k + 1 ≤ j' ∧ j =
            .bnd j') →
        P j → TN (env.insert y.name ⟨.bnd k, some d⟩) N' j := by
      rintro P j ⟨z, hz, rfl⟩ hP hp
      by_cases hzy : z = y.name
      · exfalso
        subst hzy
        rcases hP hp with ⟨x, hx⟩ | ⟨j', hj', hx⟩
        · by_cases hxy : x = y.name
          · rw [hxy, hy'] at hx; exact hwf.res_ne (Nat.le_refl k) _ hx
          · rw [hres' x hxy] at hx; exact hxy (hwf.res_inj hx).symm
        · exact hwf.res_ne (by omega) _ hx
      · exact ⟨z, ⟨hzy, hz⟩, by rw [hres' z hzy]⟩
    have H2' : ∀ i, (L i).isSome → OwnFv (env.insert y.name ⟨.bnd k, some d⟩) (k + 1)
        (bF (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)).1 φ.fv i →
        (bF (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)).2.Cl tbl
          (TN (env.insert y.name ⟨.bnd k, some d⟩) N') i := by
      intro i hi ho
      have h := (Cl_app_nil rfl rfl).1 (H2 i hi (OwnFv_exist hk ho))
      have := Cl_restrict (bF_progFv φ _ d (k + 1) hg) h ho
      refine Cl.mono (fun j ⟨h1, h2⟩ => hown j h1 ?_ h2) (fun _ h => h) (fun _ h => h) this
      rintro (⟨x, -, hx⟩ | ⟨j', hj', -, hx⟩)
      · exact .inl ⟨x, hx⟩
      · exact .inr ⟨j', hj', hx⟩
    have H3' : ∀ i, (bF (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)).2.Cl tbl
        (fun j => (L j).isSome) i → (L i).isSome := fun i h => H3 i ((Cl_app_nil rfl rfl).2 h)
    -- The body's variables bound outside are in `N'`.
    have HN' : AncIn (env.insert y.name ⟨.bnd k, some d⟩) d φ.fv
        (TN (env.insert y.name ⟨.bnd k, some d⟩) N') := by
      intro z hz e he hlt
      by_cases hzy : z = y.name
      · subst hzy; rw [hy'] at he; cases he; omega
      · rw [hres' z hzy] at he ⊢
        obtain ⟨w, hw, hwe⟩ := HN z (by simp [Formula.fv, hz, hzy]) e he hlt
        have := hwf.res_inj hwe; subst this
        exact ⟨z, ⟨hzy, hw⟩, by rw [hres' z hzy]⟩
    have ih := bF_safe φ _ d (k + 1) hwf' hg L N' HN' HL H1' H2' H3'
    -- The binder's check is the body's restriction of `y`.
    have hbind : (L (.bnd k)).isSome ↔ φ.Restricts N' y.name := by
      have hr := bF_restricts φ _ d (k + 1) hwf' hg (TN (env.insert y.name ⟨.bnd k, some d⟩) N')
        (fun j h _ => TN_fresh hwf' j h) HN' y.name
      rw [pre_TN hwf', TN_res hwf', hy'] at hr
      simp only [N', ne_eq, not_true_eq_false, false_and, false_or] at hr
      constructor
      · intro h
        have h := (Cl_app_nil rfl rfl).1 (H2 _ h (.inr ⟨k, Nat.le_refl _, by omega, rfl⟩))
        have := Cl_restrict (bF_prog φ _ d (k + 1) hg) h (.inl ⟨y.name, by rw [hy']⟩)
        refine hr.1 (Cl.mono (fun j ⟨h1, h2⟩ => hown j h1 ?_ h2) (fun _ h => h) (fun _ h => h) this)
        rintro (⟨x, hx⟩ | ⟨j', hj', -, hx⟩)
        · exact .inl ⟨x, hx⟩
        · exact .inr ⟨j', hj', hx⟩
      · intro h
        have := hr.2 h
        have := H3' _ (Cl.mono (fun j ⟨w, hw, he⟩ => he ▸ H1' w hw) (fun _ h => h) (fun _ h => h)
            this)
        exact this
    simp only [Region.app_checks, Region.app_children, Rope.toList_cat, Rope.toList_one,
      ChecksOK_append, ChecksOK_singleton, AllOK_cat, Formula.Safe, Formula.fv]
    rw [isSome_iff_le HL, hbind, FvOK_hidden (env := env) (hidden := fun z => z == y.name)
      (fun z hz e he hlt => by simp at hz; subst hz; rw [hy'] at he; cases he; omega)
      (fun z hz => hres' z (by simpa using hz))] at *
    have hAll : AllOK tbl L (d + 1) (Rope.nil : Rope Region) := trivial
    constructor
    · rintro ⟨⟨hc, hb⟩, ha, -⟩
      obtain ⟨hs, hf⟩ := ih.1 ⟨hc, ha⟩
      exact ⟨⟨hb, hs⟩, hf⟩
    · rintro ⟨⟨hb, hs⟩, hf⟩
      obtain ⟨hc, ha⟩ := ih.2 ⟨hs, hf⟩
      exact ⟨⟨hc, hb⟩, ha, hAll⟩
  | .and φ ψ, env, d, k, hwf, hg, L, N, HN, HL, H1, H2, H3 => by
    have hk1 := bF_k env d φ k
    have hk2 := bF_k env d ψ (bF env d φ k).1
    have hwf1 : WF env d (bF env d φ k).1 := hwf.mono (Nat.le_refl _) hk1
    have pA := bF_prog φ env d k hg.1
    have pB := bF_prog ψ env d (bF env d φ k).1 hg.2
    let M := (Formula.and φ ψ).Restricts N
    have H1M : ∀ z, M z → (L (env.res z).id).isSome :=
      fun z hz => C_of_restricted (.and φ ψ) env d k hwf hg L N HN H1 H3 z (.inr hz)
    rw [bF_and] at H2 H3 ⊢
    simp only [Formula.fv] at H2
    have hsplit := fun i => @bF_and_split tbl φ ψ env d k hwf hg (TN env N) (fun j h _ => TN_fresh
        hwf j h) HN M
      (fun z hz => Formula.restricts_and_base ((TN_res hwf).1 hz))
      (fun z h => Formula.restricts_and_closed_left h) (fun z h =>
          Formula.restricts_and_closed_right h) i
    let TS : Id → Prop := fun j => TN env N j ∨ ∃ z, M z ∧ j = (env.res z).id
    have hTS : ∀ j, TS j → TN env M j := by
      rintro j (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨w, Formula.restricts_and_base hw, rfl⟩
      · exact ⟨w, hw, rfl⟩
    have hpreTS : (fun z => TS (env.res z).id) = M := pred_ext fun z =>
      ⟨by rintro (h | ⟨w, hw, he⟩)
          · exact Formula.restricts_and_base ((TN_res hwf).1 h)
          · exact (hwf.res_inj he) ▸ hw,
       fun h => .inr ⟨z, h, rfl⟩⟩
    have H2A : ∀ i, (L i).isSome → OwnFv env k (bF env d φ k).1 φ.fv i →
        (bF env d φ k).2.Cl tbl (TN env M) i := by
      intro i hi ho
      rcases hsplit i (H2 i hi (ho.mono (Nat.le_refl _) hk2 (fun x hx => by simp [hx]))) with h | h
      · exact Cl.mono hTS (fun _ h => h) (fun _ h => h) h
      · rcases ho with ⟨z, -, rfl⟩ | ⟨j, hj, hj', rfl⟩
        · have := (bF_restricts ψ env d _ hwf1 hg.2 TS (by
            rintro j hj _ (h | ⟨w, -, hw⟩)
            · exact TN_fresh hwf j (by omega) h
            · exact hwf.res_ne (by omega) w hw.symm)
            (HN.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => .inl h) z).1 h
          rw [hpreTS] at this
          rcases this with h | h
          · exact .base (hTS _ h)
          · exact .base ⟨z, Formula.restricts_and_closed_right h, rfl⟩
        · exfalso
          rcases Cl_own pB h with (h | ⟨w, -, hw⟩) | ⟨w, hw⟩ | ⟨j', hj1, -, hw⟩
          · exact TN_fresh hwf j hj h
          · exact hwf.res_ne hj w hw.symm
          · exact hwf.res_ne hj w hw.symm
          · cases hw; omega
    have H2B : ∀ i, (L i).isSome → OwnFv env (bF env d φ k).1 (bF env d ψ (bF env d φ k).1).1 ψ.fv
        i →
        (bF env d ψ (bF env d φ k).1).2.Cl tbl (TN env M) i := by
      intro i hi ho
      rcases hsplit i (H2 i hi (ho.mono hk1 (Nat.le_refl _) (fun x hx => by simp [hx]))) with h | h
      · rcases ho with ⟨z, -, rfl⟩ | ⟨j, hj, hj', rfl⟩
        · have := (bF_restricts φ env d k hwf hg.1 TS (by
            rintro j hj _ (h | ⟨w, -, hw⟩)
            · exact TN_fresh hwf j hj h
            · exact hwf.res_ne hj w hw.symm)
            (HN.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => .inl h) z).1 h
          rw [hpreTS] at this
          rcases this with h | h
          · exact .base (hTS _ h)
          · exact .base ⟨z, Formula.restricts_and_closed_left h, rfl⟩
        · exfalso
          rcases Cl_own pA h with (h | ⟨w, -, hw⟩) | ⟨w, hw⟩ | ⟨j', -, hj2, hw⟩
          · exact TN_fresh hwf j (by omega) h
          · exact hwf.res_ne (by omega) w hw.symm
          · exact hwf.res_ne (by omega) w hw.symm
          · cases hw; omega
      · exact Cl.mono hTS (fun _ h => h) (fun _ h => h) h
    have H3A : ∀ i, (bF env d φ k).2.Cl tbl (fun j => (L j).isSome) i → (L i).isSome := fun i h =>
      H3 i (Cl.mono (fun _ h => h) (fun _ h => by simp [h]) (fun _ h => by simp [h]) h)
    have H3B : ∀ i, (bF env d ψ (bF env d φ k).1).2.Cl tbl (fun j => (L j).isSome) i → (L
        i).isSome :=
      fun i h => H3 i (Cl.mono (fun _ h => h) (fun _ h => by simp [h]) (fun _ h => by simp [h]) h)
    have HNM : AncIn env d (Formula.and φ ψ).fv (TN env M) :=
      HN.mono (fun _ h => h) fun j ⟨w, hw, he⟩ => ⟨w, Formula.restricts_and_base hw, he⟩
    have ihA := bF_safe φ env d k hwf hg.1 L M
      (HNM.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => h) HL H1M H2A H3A
    have ihB := bF_safe ψ env d _ hwf1 hg.2 L M
      (HNM.mono (fun y hy => by simp [Formula.fv, hy]) fun _ h => h) HL H1M H2B H3B
    simp only [Region.app_checks, Region.app_children, Rope.toList_cat, ChecksOK_append, AllOK_cat,
      Formula.Safe, Formula.fv, FvOK_append]
    constructor
    · rintro ⟨⟨a1, b1⟩, a2, b2⟩
      obtain ⟨sa, fa⟩ := ihA.1 ⟨a1, a2⟩
      obtain ⟨sb, fb⟩ := ihB.1 ⟨b1, b2⟩
      exact ⟨⟨sa, sb⟩, fa, fb⟩
    · rintro ⟨⟨sa, sb⟩, fa, fb⟩
      obtain ⟨a1, a2⟩ := ihA.2 ⟨sa, fa⟩
      obtain ⟨b1, b2⟩ := ihB.2 ⟨sb, fb⟩
      exact ⟨⟨a1, b1⟩, a2, b2⟩

end

/-! ## The worklist computes the closure -/

section Close

theorem tm_get?_insert {α β : Type} [Ord α] [DecidableEq α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (m : Std.TreeMap α β compare) (a b : α) (v : β) :
    (m.insert a v)[b]? = if b = a then some v else m[b]? := by
  simp only [Std.TreeMap.getElem?_insert]
  by_cases h : b = a
  · subst h; simp
  · have : compare a b ≠ .eq := fun he => h (Std.LawfulEqCmp.eq_of_compare he).symm
    simp [this, h]

theorem hm_getD_insert {α β : Type} [BEq α] [DecidableEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (a b : α) (v fb : β) :
    (m.insert a v).getD b fb = if b = a then v else m.getD b fb := by
  rw [Std.HashMap.getD_insert]
  by_cases h : b = a
  · subst h; simp
  · have : (a == b) = false := by simpa using fun he : a = b => h he.symm
    simp [this, h]

/-- Inserting into the levels. -/
theorem Levels.get?_insert (lv : Levels) (i : Id) (l : Nat) (j : Id) :
    (lv.insert i l).get? j = if j = i then some l else lv.get? j := by
  cases i <;> cases j <;> simp [Levels.insert, Levels.get?, tm_get?_insert]

@[simp] theorem Levels.get?_empty (j : Id) : ({} : Levels).get? j = none := by
  cases j <;> simp [Levels.get?]

/-- Adding to a watch list. -/
theorem Watch.get_add (w : Watch) (i : Id) (r : Nat) (j : Id) :
    (w.add i r).get j = if j = i then r :: w.get i else w.get j := by
  cases i <;> cases j <;> simp [Watch.add, Watch.get, hm_getD_insert]

@[simp] theorem Watch.get_empty (j : Id) : ({} : Watch).get j = [] := by
  cases j <;> simp [Watch.get]

variable (lv₀ : Levels) (d : Nat)

/-- The levels and the stack, after marking the ids `ins` (in this order): an id restricted
before keeps its level, a marked one has `d`; the marked ids are distinct and new; the stack holds
distinct marked ids. -/
structure J (lv : Levels) (st ins : List Id) : Prop where
  get : ∀ i, lv.get? i = match lv₀.get? i with | some l => some l | none => if i ∈ ins then some d
      else none
  nodup : ins.Nodup
  fresh : ∀ i ∈ ins, lv₀.get? i = none
  st_nodup : st.Nodup
  st_sub : ∀ x ∈ st, x ∈ ins

variable {lv₀ d}

theorem J.isSome {lv : Levels} {st ins : List Id} (h : J lv₀ d lv st ins) (i : Id) :
    (lv.get? i).isSome ↔ (lv₀.get? i).isSome ∨ i ∈ ins := by
  rw [h.get]; cases h0 : lv₀.get? i <;> simp

theorem J.init : J lv₀ d lv₀ [] [] := ⟨fun i => by cases lv₀.get? i <;> simp, .nil, by simp, .nil,
    by simp⟩

/-- Marking a list of ids: the marked ids are the new ones, each restricted at `d` and pushed
once. -/
theorem marks_spec : ∀ (Δ : List Id) (lv : Levels) (st ins : List Id), J lv₀ d lv st ins →
    ∃ new, (Δ.foldl (mark d) (lv, st)).2 = new.reverse ++ st ∧
      J lv₀ d (Δ.foldl (mark d) (lv, st)).1 (Δ.foldl (mark d) (lv, st)).2 (ins ++ new) ∧
      ∀ x, x ∈ new ↔ x ∈ Δ ∧ ¬ (lv.get? x).isSome
  | [], lv, st, ins, h => ⟨[], by simp, by simpa using h, by simp⟩
  | v :: Δ, lv, st, ins, h => by
    simp only [List.foldl_cons]
    have hm : mark d (lv, st) v =
        if (lv.get? v).isSome then (lv, st) else (lv.insert v d, v :: st) := rfl
    by_cases hv : (lv.get? v).isSome
    · rw [hm, ite_eq_left hv]
      obtain ⟨new, h1, h2, h3⟩ := marks_spec Δ lv st ins h
      refine ⟨new, h1, h2, fun x => ?_⟩
      rw [h3]
      constructor
      · rintro ⟨hx, hn⟩; exact ⟨List.mem_cons_of_mem _ hx, hn⟩
      · rintro ⟨hx, hn⟩
        rcases List.mem_cons.1 hx with hx | hx
        · subst hx; exact absurd hv hn
        · exact ⟨hx, hn⟩
    · rw [hm, ite_eq_right hv]
      have hvi : v ∉ ins := fun hm => hv ((h.isSome v).2 (.inr hm))
      have hv0 : lv₀.get? v = none := by
        cases h0 : lv₀.get? v
        · rfl
        · exact absurd ((h.isSome v).2 (.inl (by simp [h0]))) hv
      have h' : J lv₀ d (lv.insert v d) (v :: st) (ins ++ [v]) := by
        refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
        · rw [Levels.get?_insert, h.get]
          by_cases hi : i = v
          · subst hi; simp [hv0]
          · simp [hi]
        · exact List.nodup_append.2 ⟨h.nodup, (List.nodup_cons.2 ⟨by simp, .nil⟩),
            by simp; exact fun _ hm he => hvi (he ▸ hm)⟩
        · intro i hi
          simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with hi | rfl
          · exact h.fresh i hi
          · exact hv0
        · exact List.nodup_cons.2 ⟨fun hm => hvi (h.st_sub v hm), h.st_nodup⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp
          · exact List.mem_append_left _ (h.st_sub x hx)
      obtain ⟨new, h1, h2, h3⟩ := marks_spec Δ _ _ _ h'
      refine ⟨v :: new, by rw [h1]; simp, by simpa using h2, fun x => ?_⟩
      rw [List.mem_cons, h3, Levels.get?_insert]
      by_cases hx : x = v
      · subst hx; simp [hv]
      · simp [hx]

end Close

section Close2

theorem bang_eq {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : xs[i]! = (xs[i]?).getD default
    := by
  rw [Array.getElem!_eq_getD]; unfold Array.getD; split <;> simp_all

theorem bang_set (xs : Array Nat) (k j n : Nat) (hk : k < xs.size) :
    (xs.set! k n)[j]! = if j = k then n else xs[j]! := by
  rw [bang_eq, bang_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : j = k
  · subst h; simp [hk]
  · simp [Ne.symm h, h]

theorem bang_push (xs : Array Nat) (x j : Nat) : (xs.push x)[j]! = if j = xs.size then x else
    xs[j]! := by
  rw [bang_eq, bang_eq, Array.getElem?_push]; split <;> simp

theorem count_cons' (a b : Nat) (l : List Nat) : (a :: l).count b = l.count b + if b = a then 1
    else 0 := by
  rw [List.count_cons]
  by_cases h : b = a
  · subst h; simp
  · have : (a == b) = false := by simpa using fun he : a = b => h he.symm
    simp [this, h]

/-- Decrementing the counters of `ks`: each counter loses its number of occurrences in `ks`, and
the conclusions of the rules whose counter reaches zero are marked. -/
theorem decr_spec (rs : Array (Id × List Id)) (d : Nat) : ∀ (ks : List Nat) (cnt : Array Nat)
    (s : Levels × List Id), (∀ k ∈ ks, k < cnt.size) → (∀ k, ks.count k ≤ cnt[k]!) →
    ∃ Δ : List Id, (decr rs d ks cnt s).2 = Δ.foldl (mark d) s ∧
      (decr rs d ks cnt s).1.size = cnt.size ∧
      (∀ k, (decr rs d ks cnt s).1[k]! = cnt[k]! - ks.count k) ∧
      (∀ x ∈ Δ, ∃ k ∈ ks, x = rs[k]!.1 ∧ cnt[k]! = ks.count k) ∧
      (∀ k ∈ ks, cnt[k]! = ks.count k → rs[k]!.1 ∈ Δ)
  | [], cnt, s, _, _ => ⟨[], rfl, rfl, by simp [decr], by simp, by simp⟩
  | k :: ks, cnt, s, hlt, hle => by
    have hk : k < cnt.size := hlt k (by simp)
    have hck : ks.count k + 1 ≤ cnt[k]! := by have := hle k; rw [count_cons'] at this; simpa using
        this
    have h1 : ∀ j, (cnt.set! k (cnt[k]! - 1))[j]! = if j = k then cnt[k]! - 1 else cnt[j]! :=
      fun j => bang_set cnt k j _ hk
    have hsz : (cnt.set! k (cnt[k]! - 1)).size = cnt.size := by simp
    have hdecr : decr rs d (k :: ks) cnt s = decr rs d ks (cnt.set! k (cnt[k]! - 1))
        (if cnt[k]! - 1 = 0 then mark d s rs[k]!.1 else s) := by
      simp only [decr]; by_cases h : cnt[k]! - 1 = 0 <;> simp [h]
    obtain ⟨Δ', e1, e2, e3, e4, e5⟩ := decr_spec rs d ks (cnt.set! k (cnt[k]! - 1))
      (if cnt[k]! - 1 = 0 then mark d s rs[k]!.1 else s)
      (fun j hj => by rw [hsz]; exact hlt j (by simp [hj]))
      (fun j => by
        rw [h1]
        have := hle j
        rw [count_cons'] at this
        by_cases hj : j = k
        · subst hj; simp only [ite_true] at this ⊢; omega
        · simp only [hj, ite_false, Nat.add_zero] at this ⊢; exact this)
    refine ⟨(if cnt[k]! - 1 = 0 then [rs[k]!.1] else []) ++ Δ', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdecr, e1, List.foldl_append]
      by_cases h : cnt[k]! - 1 = 0 <;> simp [h]
    · rw [hdecr, e2, hsz]
    · intro j
      rw [hdecr, e3, h1, count_cons']
      by_cases hj : j = k
      · subst hj; simp only [ite_true]; omega
      · simp [hj]
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · by_cases h : cnt[k]! - 1 = 0
        · simp only [h, ite_true, List.mem_singleton] at hx
          refine ⟨k, by simp, hx, ?_⟩
          rw [count_cons']; simp; omega
        · simp [h] at hx
      · obtain ⟨j, hj, rfl, hc⟩ := e4 x hx
        refine ⟨j, List.mem_cons_of_mem _ hj, rfl, ?_⟩
        rw [h1] at hc
        rw [count_cons']
        by_cases hjk : j = k
        · subst hjk; simp only [ite_true] at hc ⊢; omega
        · simp only [hjk, ite_false] at hc ⊢; simp [hc]
    · intro j hj hc
      rw [count_cons'] at hc
      simp only [List.mem_append]
      by_cases hjs : j ∈ ks
      · refine .inr (e5 j hjs ?_)
        rw [h1]
        by_cases hjk : j = k
        · subst hjk; simp only [ite_true] at hc ⊢; omega
        · simp only [hjk, ite_false, Nat.add_zero] at hc ⊢; exact hc
      · have hjk : j = k := by
          rcases List.mem_cons.1 hj with h | h
          · exact h
          · exact absurd h hjs
        subst hjk
        have : ks.count j = 0 := List.count_eq_zero.2 hjs
        simp only [this, ite_true] at hc
        left; simp [show cnt[j]! - 1 = 0 by omega]

variable (lv₀ : Levels)

/-- An id that is not restricted before: a premise still to restrict. -/
def pend0 (p : Id) : Bool := !(lv₀.get? p).isSome

/-- One rule's counter is its premises not restricted before; the watch lists gain one entry per
such premise. -/
theorem initRule_spec (k : Nat) : ∀ (ps : List Id) (n : Nat) (w : Watch),
    (initRule lv₀ k ps n w).1 = n + ps.countP (pend0 lv₀) ∧
    ∀ v j, ((initRule lv₀ k ps n w).2.get v).count j =
      (w.get v).count j + (if j = k ∧ ¬ (lv₀.get? v).isSome then ps.count v else 0)
  | [], n, w => ⟨by simp [initRule], by simp [initRule]⟩
  | p :: ps, n, w => by
    simp only [initRule]
    by_cases hp : (lv₀.get? p).isSome
    · have hp' : (lv₀.get? p).isNone = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2⟩ := initRule_spec k ps n w
      refine ⟨by rw [h1, List.countP_cons]; simp [pend0, hp], fun v j => ?_⟩
      rw [h2]
      by_cases hv : v = p
      · subst hv; simp [hp]
      · simp [Ne.symm hv]
    · have hp' : (lv₀.get? p).isNone = true := by simpa using hp
      simp only [hp', ite_true]
      obtain ⟨h1, h2⟩ := initRule_spec k ps (n + 1) (w.add p k)
      refine ⟨by rw [h1, List.countP_cons]; simp [pend0, hp]; omega, fun v j => ?_⟩
      rw [h2, Watch.get_add]
      by_cases hv : v = p
      · subst hv
        by_cases hj : j = k
        · subst hj; simp [hp]; omega
        · simp [hp, hj, Ne.symm hj]
      · simp [hv, Ne.symm hv]

/-- Every rule's counter and watch lists, and the conclusions of the rules with no premise left. -/
theorem initRules_spec : ∀ (rs : List (Id × List Id)) (k : Nat) (cnt : Array Nat) (w : Watch)
    (zs : List Id), cnt.size = k →
    (initRules lv₀ rs k cnt w zs).1.size = k + rs.length ∧
    (∀ j, j < k → (initRules lv₀ rs k cnt w zs).1[j]! = cnt[j]!) ∧
    (∀ j (h : j < rs.length), (initRules lv₀ rs k cnt w zs).1[k + j]! = rs[j].2.countP (pend0
        lv₀)) ∧
    (∀ v i, ((initRules lv₀ rs k cnt w zs).2.1.get v).count i = (w.get v).count i +
      (if k ≤ i ∧ i < k + rs.length ∧ ¬ (lv₀.get? v).isSome then (rs[i - k]!).2.count v else 0)) ∧
    (∀ x, x ∈ (initRules lv₀ rs k cnt w zs).2.2 ↔
      x ∈ zs ∨ ∃ j, ∃ h : j < rs.length, rs[j].2.countP (pend0 lv₀) = 0 ∧ x = rs[j].1)
  | [], k, cnt, w, zs, h => by
    refine ⟨by simp [initRules, h], fun j _ => rfl, by simp, fun v i => ?_, by simp [initRules]⟩
    simp only [initRules, List.length_nil, Nat.add_zero]
    rw [ite_eq_right (by omega)]; simp
  | (c, ps) :: rs, k, cnt, w, zs, h => by
    simp only [initRules]
    obtain ⟨r1, r2⟩ := initRule_spec lv₀ k ps 0 w
    simp only [Nat.zero_add] at r1
    obtain ⟨i1, i2, i3, i4, i5⟩ := initRules_spec rs (k + 1) (cnt.push (initRule lv₀ k ps 0 w).1)
      (initRule lv₀ k ps 0 w).2 (if (initRule lv₀ k ps 0 w).1 == 0 then c :: zs else zs) (by simp
          [h])
    refine ⟨by rw [i1]; simp; omega, fun j hj => ?_, fun j hj => ?_, fun v i => ?_, fun x => ?_⟩
    · rw [i2 j (by omega), bang_push]; simp [show j ≠ cnt.size by omega]
    · cases j with
      | zero =>
        rw [show k + 0 = k by omega, i2 k (by omega), bang_push, r1]
        simp [h]
      | succ j =>
        rw [show k + (j + 1) = k + 1 + j by omega, i3 j (by simpa using hj)]
        simp
    · rw [i4, r2]
      by_cases hik : i = k
      · subst hik; simp; intro h1; omega
      · by_cases hi : k + 1 ≤ i ∧ i < k + 1 + rs.length ∧ ¬ (lv₀.get? v).isSome
        · have : i - k = (i - (k + 1)) + 1 := by omega
          rw [ite_eq_left hi, ite_eq_right (by simp [hik]), ite_eq_left ⟨by omega, by simp; omega, hi.2.2⟩, this]
          simp
        · rw [ite_eq_right hi, ite_eq_right (by simp [hik])]
          symm; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; exact hi ⟨by omega, by simp at h2; omega, h3⟩
    · rw [i5]
      constructor
      · rintro (hx | ⟨j, hj, h0, rfl⟩)
        · by_cases h0 : (initRule lv₀ k ps 0 w).1 = 0
          · simp only [h0, beq_self_eq_true, ite_true, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact .inr ⟨0, by simp, by simpa [r1] using h0, rfl⟩
            · exact .inl hx
          · simp only [beq_iff_eq, h0, ite_false] at hx; exact .inl hx
        · exact .inr ⟨j + 1, by simpa using hj, by simpa using h0, by simp⟩
      · rintro (hx | ⟨j, hj, h0, rfl⟩)
        · left
          by_cases h0 : (initRule lv₀ k ps 0 w).1 = 0
          · simp [h0, hx]
          · simp [h0, hx]
        · cases j with
          | zero =>
            left
            simp only [List.getElem_cons_zero] at h0 ⊢
            simp [r1, h0]
          | succ j => exact .inr ⟨j, by simpa using hj, by simpa using h0, by simp⟩

end Close2

section Close3

variable (lv₀ : Levels) (d : Nat) (fs : List Id) (rs : List (Id × List Id))

/-- The closure the worklist computes. -/
def Cls : Id → Prop := Cl fs rs (fun j => (lv₀.get? j).isSome)

/-- A premise still to propagate: not restricted before, and not yet popped. -/
def pend (ins st : List Id) (p : Id) : Bool :=
  !(lv₀.get? p).isSome && !(decide (p ∈ ins) && !decide (p ∈ st))

/-- The invariant of the propagation. -/
structure Inv (w : Watch) (fuel : Nat) (cnt : Array Nat) (lv : Levels) (st ins : List Id) : Prop
    where
  j : J lv₀ d lv st ins
  sound : ∀ i ∈ ins, Cls lv₀ fs rs i
  facts : ∀ i ∈ fs, (lv.get? i).isSome
  size : cnt.size = rs.length
  hcnt : ∀ k (h : k < rs.length), cnt[k]! = rs[k].2.countP (pend lv₀ ins st)
  hzero : ∀ k (h : k < rs.length), cnt[k]! = 0 → (lv.get? rs[k].1).isSome
  sub : ∀ i ∈ ins, i ∈ fs ++ rs.map (·.1)
  fuel : fs.length + rs.length ≤ fuel + (ins.length - st.length)
  watch : ∀ v, ¬ (lv₀.get? v).isSome → ∀ k,
    (w.get v).count k = if h : k < rs.length then rs[k].2.count v else 0

theorem countP_le_of_count {l : List Id} {p : Id → Bool} {v : Id} (hv : p v = true) :
    l.count v ≤ l.countP p := by
  rw [List.count_eq_countP]
  exact List.countP_mono_left fun x _ hx => by simp at hx; subst hx; exact hv

theorem countP_sub_count {p : Id → Bool} {v : Id} (hv : p v = true) : ∀ l : List Id,
    l.countP (fun x => p x && x != v) = l.countP p - l.count v
  | [] => by simp
  | a :: l => by
    rw [List.countP_cons, List.countP_cons, List.count_cons, countP_sub_count hv l]
    have h1 := countP_le_of_count (l := l) hv
    by_cases ha : a = v
    · subst ha; simp only [hv, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_false,
        ite_true, beq_self_eq_true, Nat.add_zero]; omega
    · have : (a == v) = false := by simpa using ha
      have : (a != v) = true := by simpa using ha
      cases hpa : p a <;> simp_all
      omega

theorem eq_of_countP_eq_count {p : Id → Bool} {v : Id} (hv : p v = true) : ∀ {l : List Id},
    l.countP p = l.count v → ∀ x ∈ l, p x = true → x = v
  | [], _, x, hx, _ => by simp at hx
  | a :: l, h, x, hx, hpx => by
    rw [List.countP_cons, List.count_cons] at h
    have h1 := countP_le_of_count (l := l) hv
    by_cases ha : a = v
    · subst ha
      simp only [hv, ite_true, beq_self_eq_true] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact eq_of_countP_eq_count hv (by omega) x hx hpx
    · have hav : (a == v) = false := by simpa using ha
      simp only [hav, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      cases hpa : p a
      · simp only [hpa, Bool.false_eq_true, ite_false, Nat.add_zero] at h
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hpa] at hpx; cases hpx
        · exact eq_of_countP_eq_count hv h x hx hpx
      · simp only [hpa, ite_true] at h; omega

theorem toArray_bang (rs : List (Id × List Id)) {k : Nat} (h : k < rs.length) : rs.toArray[k]! =
    rs[k] := by
  rw [bang_eq]; simp [h]

theorem J.length_le {lv : Levels} {st ins : List Id} (h : J lv₀ d lv st ins) : st.length ≤
    ins.length :=
  List.Nodup.length_le_of_subset h.st_nodup h.st_sub

variable {lv₀ d fs rs}

open Classical in
/-- The levels the closure `C` gives, from `L`, at depth `e`. -/
noncomputable def tgt (L : Id → Option Nat) (e : Nat) (C : Id → Prop) (i : Id) : Option Nat :=
  match L i with | some l => some l | none => if C i then some e else none

theorem ext_eq_tgt (L : Id → Option Nat) (e : Nat) (R : Region) :
    ext tbl L e R = tgt L e (R.Cl tbl fun j => (L j).isSome) := rfl

/-- When nothing is left to propagate, the levels are the closure's. -/
theorem Inv.final {w : Watch} {fuel : Nat} {cnt : Array Nat} {lv : Levels} {ins : List Id}
    (h : Inv lv₀ d fs rs w fuel cnt lv [] ins) (i : Id) :
    lv.get? i = tgt lv₀.get? d (Cls lv₀ fs rs) i := by
  rw [h.j.get]
  unfold tgt
  cases h0 : lv₀.get? i with
  | some l => rfl
  | none =>
    simp only
    have hin : i ∈ ins ↔ Cls lv₀ fs rs i := by
      constructor
      · exact h.sound i
      · intro hc
        have := Cl.least (S := fun i => (lv.get? i).isSome)
          (fun j hj => (h.j.isSome j).2 (.inl hj)) (fun j hj => h.facts j hj)
          (fun c ps hm hps => by
            obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.1 hm
            have h0 : cnt[k]! = 0 := by
              rw [h.hcnt k hk, List.countP_eq_zero]
              intro p hp
              rw [he] at hp
              have := (h.j.isSome p).1 (hps p hp)
              simp only [pend, List.not_mem_nil, decide_false, Bool.not_false, Bool.and_true,
                Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
                    Option.isNone_iff_eq_none,
                decide_eq_false_iff_not, not_and, Classical.not_not]
              rcases this with h1 | h1
              · intro h2; rw [h2] at h1; cases h1
              · intro _; exact h1
            have := h.hzero k hk h0
            rwa [he] at this) hc
        rcases (h.j.isSome i).1 this with h1 | h1
        · rw [h0] at h1; cases h1
        · exact h1
    by_cases hc : Cls lv₀ fs rs i
    · simp [hin.2 hc, hc]
    · simp [show i ∉ ins from fun hm => hc (hin.1 hm), hc]

theorem pend_false {ins st : List Id} {p : Id} :
    pend lv₀ ins st p = false ↔ (lv₀.get? p).isSome ∨ (p ∈ ins ∧ p ∉ st) := by
  unfold pend
  cases h : (lv₀.get? p).isSome <;> by_cases h1 : p ∈ ins <;> by_cases h2 : p ∈ st <;> simp [
      h1, h2]

/-- Popping `v` removes it from the premises still to propagate. -/
theorem pend_pop {lv : Levels} {v : Id} {st ins new : List Id} (h : J lv₀ d lv (v :: st) ins)
    (hnew : ∀ x ∈ new, ¬ (lv.get? x).isSome) (p : Id) :
    pend lv₀ (ins ++ new) (new.reverse ++ st) p = (pend lv₀ ins (v :: st) p && p != v) := by
  have hv : v ∈ ins := h.st_sub v (by simp)
  have hvst : v ∉ st := (List.nodup_cons.1 h.st_nodup).1
  by_cases hp : p ∈ new
  · have hpi : p ∉ ins := fun hm => hnew p hp ((h.isSome p).2 (.inr hm))
    have hpv : p ≠ v := fun he => hpi (he ▸ hv)
    simp [pend, hp, hpi, hpv]
  · by_cases hpv : p = v
    · subst hpv; simp [pend, hv, hvst, hp]
    · simp [pend, hp, hpv]

/-- The propagation computes the closure, within its fuel. -/
theorem propagate_spec (w : Watch) : ∀ (fuel : Nat) (cnt : Array Nat) (lv : Levels) (st ins : List
    Id),
    Inv lv₀ d fs rs w fuel cnt lv st ins →
    ∀ i, (propagate rs.toArray d w fuel cnt lv st).get? i = tgt lv₀.get? d (Cls lv₀ fs rs) i
  | 0, cnt, lv, [], ins, h => by simp only [propagate]; exact h.final
  | _ + 1, cnt, lv, [], ins, h => by simp only [propagate]; exact h.final
  | 0, cnt, lv, v :: st, ins, h => by
    exfalso
    have h1 := h.fuel
    have h2 := h.j.length_le
    have h3 : ins.length ≤ (fs ++ rs.map (·.1)).length :=
      List.Nodup.length_le_of_subset h.j.nodup h.sub
    simp only [List.length_append, List.length_map, List.length_cons] at h1 h2 h3
    omega
  | f + 1, cnt, lv, v :: st, ins, h => by
    have hv_ins : v ∈ ins := h.j.st_sub v (by simp)
    have hv0 : lv₀.get? v = none := h.j.fresh v hv_ins
    have hv0' : ¬ (lv₀.get? v).isSome := by simp [hv0]
    have hpv : pend lv₀ ins (v :: st) v = true := by simp [pend, hv0, hv_ins]
    have hw := h.watch v hv0'
    have hlt : ∀ k ∈ w.get v, k < cnt.size := fun k hk => by
      have := hw k
      have hpos := List.count_pos_iff.2 hk
      rw [h.size]
      split at this
      · assumption
      · omega
    have hle : ∀ k, (w.get v).count k ≤ cnt[k]! := fun k => by
      rw [hw k]
      split
      · rename_i hk; rw [h.hcnt k hk]; exact countP_le_of_count hpv
      · exact Nat.zero_le _
    obtain ⟨Δ, e1, e2, e3, e4, e5⟩ := decr_spec rs.toArray d (w.get v) cnt (lv, st) hlt hle
    have hJ' : J lv₀ d lv st ins := ⟨h.j.get, h.j.nodup, h.j.fresh,
      (List.nodup_cons.1 h.j.st_nodup).2, fun x hx => h.j.st_sub x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨new, h1, h2, h3⟩ := marks_spec Δ lv st ins hJ'
    simp only [propagate]
    generalize hD : decr rs.toArray d (w.get v) cnt (lv, st) = D at e1 e2 e3
    obtain ⟨cnt', lv', st'⟩ := D
    simp only at e1 e2 e3 ⊢
    rw [← e1] at h1 h2
    simp only at h1 h2
    have hnew : ∀ x ∈ new, ¬ (lv.get? x).isSome := fun x hx => ((h3 x).1 hx).2
    have hIn : ∀ x, (lv.get? x).isSome → (lv'.get? x).isSome := fun x hx => by
      rw [h2.isSome]
      rcases (h.j.isSome x).1 hx with h' | h'
      · exact .inl h'
      · exact .inr (List.mem_append_left _ h')
    have hΔ : ∀ x ∈ Δ, (lv'.get? x).isSome := fun x hx => by
      by_cases hl : (lv.get? x).isSome
      · exact hIn x hl
      · rw [h2.isSome]; exact .inr (List.mem_append_right _ ((h3 x).2 ⟨hx, hl⟩))
    have hrule : ∀ k ∈ w.get v, cnt[k]! = (w.get v).count k → ∃ hk : k < rs.length,
        rs.toArray[k]! = rs[k] ∧ ∀ p ∈ rs[k].2, pend lv₀ ins (v :: st) p = true → p = v := by
      intro k hk hc
      have hk' : k < rs.length := h.size ▸ hlt k hk
      refine ⟨hk', toArray_bang rs hk', ?_⟩
      have := hw k
      rw [dite_eq_left hk'] at this
      rw [h.hcnt k hk', this] at hc
      exact eq_of_countP_eq_count hpv hc
    refine propagate_spec w f cnt' lv' st' (ins ++ new) ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.watch⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.sound x hx
      · obtain ⟨hxΔ, -⟩ := (h3 x).1 hx
        obtain ⟨k, hk, rfl, hc⟩ := e4 x hxΔ
        obtain ⟨hk', he, hps⟩ := hrule k hk hc
        rw [he]
        refine Cl.rule (List.getElem_mem hk') fun p hp => ?_
        cases hpp : pend lv₀ ins (v :: st) p
        · rcases pend_false.1 hpp with h0 | ⟨h0, -⟩
          · exact .base h0
          · exact h.sound p h0
        · rw [hps p hp hpp]; exact h.sound v hv_ins
    · exact fun i hi => hIn i (h.facts i hi)
    · rw [e2, h.size]
    · intro k hk
      rw [e3, h.hcnt k hk, hw k, dite_eq_left hk, ← countP_sub_count hpv]
      refine List.countP_congr fun p _ => ?_
      rw [h1, pend_pop h.j hnew p]
    · intro k hk hz
      rw [e3] at hz
      by_cases hc : (w.get v).count k = 0
      · rw [hc, Nat.sub_zero] at hz
        exact hIn _ (h.hzero k hk hz)
      · have hkm : k ∈ w.get v := List.count_pos_iff.1 (Nat.pos_of_ne_zero hc)
        have := hle k
        have hce : cnt[k]! = (w.get v).count k := by omega
        have := hΔ _ (e5 k hkm hce)
        rwa [toArray_bang rs hk] at this
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.sub x hx
      · obtain ⟨hxΔ, -⟩ := (h3 x).1 hx
        obtain ⟨k, hk, rfl, -⟩ := e4 x hxΔ
        have hk' : k < rs.length := h.size ▸ hlt k hk
        rw [toArray_bang rs hk']
        exact List.mem_append_right _ (List.mem_map.2 ⟨rs[k], List.getElem_mem hk', rfl⟩)
    · have h4 := h.fuel
      have h5 := h.j.length_le
      rw [h1]
      simp only [List.length_append, List.length_reverse, List.length_cons] at h4 h5 ⊢
      omega

/-- `closeRules` computes the closure, at depth `d`. -/
theorem closeRules_get (f : Rope Id) (rs : List (Id × List Id)) (i : Id) :
    (closeRules lv₀ d f rs).get? i = tgt lv₀.get? d (Cls lv₀ f.toList rs) i := by
  unfold closeRules
  simp only
  obtain ⟨i1, -, i3, i4, i5⟩ := initRules_spec lv₀ rs 0 #[] {} [] rfl
  generalize hI : initRules lv₀ rs 0 #[] {} [] = I at i1 i3 i4 i5
  obtain ⟨cnt, w, zs⟩ := I
  simp only [Nat.zero_add, Watch.get_empty, List.count_nil, Nat.zero_le, true_and,
    List.not_mem_nil, false_or, Nat.sub_zero] at i1 i3 i4 i5 ⊢
  rw [← List.foldl_append]
  obtain ⟨new, h1, h2, h3⟩ := marks_spec (f.toList ++ zs) lv₀ [] [] J.init
  simp only [List.append_nil, List.nil_append] at h1 h2
  apply propagate_spec (fs := f.toList) (rs := rs) w
  refine ⟨h2, ?_, ?_, i1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, -⟩ := (h3 x).1 hx
    rcases List.mem_append.1 hx with hx | hx
    · exact .fact hx
    · obtain ⟨j, hj, h0, rfl⟩ := (i5 x).1 hx
      refine Cl.rule (List.getElem_mem hj) fun p hp => .base ?_
      rw [List.countP_eq_zero] at h0
      have := h0 p hp
      exact Option.isSome_iff_ne_none.2 (by simpa [pend0] using this)
  · intro x hx
    rw [h2.isSome]
    by_cases h0 : (lv₀.get? x).isSome
    · exact .inl h0
    · exact .inr ((h3 x).2 ⟨List.mem_append_left _ hx, by simpa using h0⟩)
  · intro k hk
    rw [i3 k hk, h1]
    refine List.countP_congr fun p _ => ?_
    simp [pend0, pend]
  · intro k hk hz
    rw [i3 k hk] at hz
    have hx : rs[k].1 ∈ zs := (i5 _).2 ⟨k, hk, hz, rfl⟩
    rw [h2.isSome]
    by_cases h0 : (lv₀.get? rs[k].1).isSome
    · exact .inl h0
    · exact .inr ((h3 _).2 ⟨List.mem_append_right _ hx, by simpa using h0⟩)
  · intro x hx
    obtain ⟨hx, -⟩ := (h3 x).1 hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · obtain ⟨j, hj, -, rfl⟩ := (i5 x).1 hx
      exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩)
  · rw [h1]; simp
  · intro v hv k
    rw [i4 v k]
    by_cases hk : k < rs.length
    · rw [dite_eq_left hk, ite_eq_left ⟨hk, hv⟩, getElem!_pos rs k hk]
    · rw [dite_eq_right hk, ite_eq_right (fun h => hk h.1)]

/-- Restricting the facts of a region without rules. -/
theorem facts_fold (fs : List Id) : ∀ (lv : Levels) (i : Id),
    (fs.foldl (fun lv i => if (lv.get? i).isSome then lv else lv.insert i d) lv).get? i =
      match lv.get? i with | some l => some l | none => if i ∈ fs then some d else none := by
  induction fs with
  | nil => intro lv i; cases h : lv.get? i <;> simp [h]
  | cons x fs ih =>
    intro lv i
    rw [List.foldl_cons]
    by_cases hx : (lv.get? x).isSome
    · rw [ite_eq_left hx, ih]
      cases h : lv.get? i with
      | some l => rfl
      | none =>
        have : i ≠ x := fun he => by subst he; simp [h] at hx
        simp [this]
    · rw [ite_eq_right hx, ih, Levels.get?_insert]
      by_cases hix : i = x
      · subst hix
        have : lv.get? i = none := by simpa using hx
        simp [this]
      · simp [hix]

/-- `close` computes the closure, at depth `d`. -/
theorem close_get (R : Region) (i : Id) :
    (close lv₀ d R.facts (R.prog tbl)).get? i = ext tbl lv₀.get? d R i := by
  rw [ext_eq_tgt]
  cases h : R.prog tbl with
  | cons q qs =>
    show (closeRules lv₀ d R.facts (q :: qs)).get? i = _
    rw [closeRules_get, ← h]
    rfl
  | nil =>
    show (R.facts.foldl _ lv₀).get? i = _
    rw [Rope.foldl_eq, facts_fold]
    unfold tgt
    cases h0 : lv₀.get? i with
    | some l => rfl
    | none =>
      simp only
      have hcl : R.Cl tbl (fun j => (lv₀.get? j).isSome) i ↔ i ∈ R.facts.toList := by
        constructor
        · intro hc
          have := Cl.least (f := R.facts.toList) (r := R.prog tbl)
            (T := fun j => (lv₀.get? j).isSome)
            (S := fun i => (lv₀.get? i).isSome ∨ i ∈ R.facts.toList)
            (fun _ h => .inl h) (fun _ h => .inr h) (by simp [h]) hc
          rcases this with h' | h'
          · rw [h0] at h'; cases h'
          · exact h'
        · exact .fact
      by_cases hf : i ∈ R.facts.toList
      · simp [hf, hcl.2 hf]
      · have : ¬ R.Cl tbl (fun j => (lv₀.get? j).isSome) i := fun h' => hf (hcl.1 h')
        simp [hf, this]

end Close3

/-! ## The decision -/

theorem Rope.all_iff {α : Type} (p : α → Bool) : ∀ r : Rope α, r.all p = true ↔ ∀ x ∈ r.toList, p
    x = true
  | .nil => by simp [Rope.all]
  | .one a => by simp [Rope.all]
  | .app l r => by
    simp only [Rope.all, Bool.and_eq_true, Rope.all_iff p l, Rope.all_iff p r, Rope.toList_app,
        
      List.mem_append]
    exact ⟨fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x), fun h => ⟨fun x hx => h x (.inl hx),
      fun x hx => h x (.inr hx)⟩⟩

theorem checks_all_iff (lv : Levels) (cs : Rope (Id × Nat)) :
    cs.all (fun x => match lv.get? x.1 with | some l => decide (l ≤ x.2) | none => false) = true ↔
      ChecksOK lv.get? cs.toList := by
  rw [Rope.all_iff]
  simp only [ChecksOK]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  obtain ⟨i, m⟩ := c
  cases lv.get? i <;> simp

mutual

/-- `solve` decides `RegionOK`. -/
theorem solve_iff : (R : Region) → (lv : Levels) → (e : Nat) →
    (solve tbl lv e R = true ↔ RegionOK tbl lv.get? e R)
  | ⟨facts, rules, checks, edges, children⟩, lv, e => by
    have hext : ext tbl lv.get? e ⟨facts, rules, checks, edges, children⟩ =
        (close lv e facts (Region.prog tbl ⟨facts, rules, checks, edges, children⟩)).get? :=
      funext fun i => (close_get ⟨facts, rules, checks, edges, children⟩ i).symm
    simp only [solve, RegionOK, Bool.and_eq_true, hext,
      solveAll_iff children (close lv e facts (Region.prog tbl ⟨facts, rules, checks, edges,
          children⟩))
        (e + 1)]
    exact and_congr (checks_all_iff _ checks) Iff.rfl

theorem solveAll_iff : (ch : Rope Region) → (lv : Levels) → (e : Nat) →
    (solve.solveAll tbl lv e ch = true ↔ AllOK tbl lv.get? e ch)
  | .nil, _, _ => by simp [solve.solveAll, AllOK]
  | .one R, lv, e => by simp only [solve.solveAll, AllOK]; exact solve_iff R lv e
  | .app a b, lv, e => by
    simp only [solve.solveAll, AllOK, Bool.and_eq_true, solveAll_iff a lv e, solveAll_iff b lv e]

end

/-! ## The table of premises

`fastIsSafeB` gathers every region's edges into one table, `tbl r` the premises of rule `r`. A
rule numbered `r` is made by a binding equality whose value side is walked with the environment
collecting for `r` at the rule's depth; each occurrence there of a variable bound at that depth
is an edge `(r, _)`. No other walk collects for `r`: rule numbers are fresh, and a walk's edges
carry the numbers its environment collects for or the rules it makes (`bF_tags`). -/

mutual

/-- The edges of a region and of the regions below it. -/
def allEdges : Region → List (Nat × Id)
  | ⟨_, _, _, edges, children⟩ => edges.toList ++ allEdgesAll children

def allEdgesAll : Rope Region → List (Nat × Id)
  | .nil => []
  | .one R => allEdges R
  | .app a b => allEdgesAll a ++ allEdgesAll b

end

theorem allEdges_eq (R : Region) : allEdges R = R.edges.toList ++ allEdgesAll R.children := by
  cases R; rfl

theorem mem_allEdgesAll_cat {a b : Rope Region} {x : Nat × Id} :
    x ∈ allEdgesAll (a.cat b) ↔ x ∈ allEdgesAll a ∨ x ∈ allEdgesAll b := by
  cases a <;> cases b <;> simp [Rope.cat, allEdgesAll, or_assoc]

/-- The edges of two regions together. -/
@[simp] theorem mem_allEdges_app (a b : Region) {x : Nat × Id} :
    x ∈ allEdges (a.app b) ↔ x ∈ allEdges a ∨ x ∈ allEdges b := by
  simp only [allEdges_eq, Region.app_edges, Region.app_children, Rope.toList_cat, List.mem_append,
    mem_allEdgesAll_cat]
  constructor
  · rintro ((h | h) | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ((h | h) | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

/-- The numbers the environment collects for are below `k`. -/
def CollLt (env : Env) (k : Nat) : Prop := ∀ e r, env.coll.get? e = some r → r < k

@[simp] theorem Env.coll_insert (env : Env) (x : VarName) (b : Bind) :
    (env.insert x b).coll = env.coll := rfl

theorem Env.coll_collect (env : Env) (d r e : Nat) :
    (env.collect d r).coll.get? e = if e = d then some r else env.coll.get? e := by
  simp only [Env.collect, Std.TreeMap.get?_eq_getElem?, tm_get?_insert]

theorem hide_coll (env : Env) : ∀ dom : List Binder, (hide env dom).coll = env.coll
  | [] => rfl
  | b :: dom => by simp [hide, hide_coll _ dom]

theorem bindDom_coll (env : Env) (e : Nat) : ∀ (dom : List Binder) (k : Nat),
    (bindDom env e dom k).1.coll = env.coll
  | [], _ => rfl
  | b :: dom, k => by simp [bindDom, bindDom_coll _ e dom (k + 1)]

theorem envL_coll (env : Env) (d k : Nat) (x : VarName) (l : Term) (e : Nat) :
    (envL env d k x l).coll.get? e = if valueLeft x l then (env.collect d k).coll.get? e
      else env.coll.get? e := by
  unfold envL; split <;> rfl

theorem envR_coll (env : Env) (d k : Nat) (x : VarName) (l : Term) (e : Nat) :
    (envR env d k x l).coll.get? e = if valueLeft x l then env.coll.get? e
      else (env.collect d k).coll.get? e := by
  unfold envR; split <;> rfl

theorem valueSide_of_left {x : VarName} {l r : Term} (h : valueLeft x l = true) :
    valueSide x l r = l := by
  cases l <;> simp_all [valueLeft, valueSide]

theorem valueSide_of_right {x : VarName} {l r : Term} (h : valueLeft x l = false) :
    valueSide x l r = r := by
  cases l <;> simp_all [valueLeft, valueSide]

/-- An occurrence's edge carries a number its environment collects for. -/
theorem occEdges_tags (env : Env) (x : VarName) :
    ∀ e ∈ (occEdges env x).toList, ∃ e', env.coll.get? e' = some e.1 := by
  intro e he
  simp only [occEdges] at he
  split at he
  · simp at he
  · rename_i e' _
    split at he
    · rename_i r hr
      simp only [Rope.toList_one, List.mem_singleton] at he
      subst he
      exact ⟨e', hr⟩
    · simp at he

/-! ### The numbers of a walk's edges -/

section Tags

/-- An edge's number is one the environment collects for, or one of the walk's rules. -/
def TagsIn (env : Env) (k k' : Nat) (es : List (Nat × Id)) : Prop :=
  ∀ x ∈ es, (∃ e, env.coll.get? e = some x.1) ∨ (k ≤ x.1 ∧ x.1 < k')

theorem TagsIn.mono {env : Env} {k k' k₁ k₁' : Nat} {es : List (Nat × Id)} (h : TagsIn env k k' es)
    (h1 : k₁ ≤ k) (h2 : k' ≤ k₁') : TagsIn env k₁ k₁' es :=
  fun x hx => (h x hx).imp id fun ⟨a, b⟩ => ⟨by omega, by omega⟩

theorem TagsIn.app {env : Env} {k k' : Nat} {a b : Region} (ha : TagsIn env k k' (allEdges a))
    (hb : TagsIn env k k' (allEdges b)) : TagsIn env k k' (allEdges (a.app b)) := by
  intro x hx
  rcases (mem_allEdges_app a b).1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem allEdgesAll_of_nil {ch : Rope Region} (h : ch.toList = []) : allEdgesAll ch = [] := by
  induction ch with
  | nil => rfl
  | one => simp at h
  | app a b iha ihb =>
    simp only [Rope.toList_app, List.append_eq_nil_iff] at h
    simp [allEdgesAll, iha h.1, ihb h.2]

theorem TagsIn.of_occ {env : Env} {k k' : Nat} (x : VarName) {R : Region} (hR : R.edges = occEdges
    env x)
    (hc : R.children.toList = []) : TagsIn env k k' (allEdges R) := by
  intro y hy
  rw [allEdges_eq, hR, allEdgesAll_of_nil hc, List.append_nil] at hy
  exact .inl (occEdges_tags env x y hy)

theorem TagsIn.of_nil {env : Env} {k k' : Nat} {R : Region} (he : R.edges.toList = [])
    (hc : R.children.toList = []) : TagsIn env k k' (allEdges R) := by
  intro y hy
  rw [allEdges_eq, he, allEdgesAll_of_nil hc] at hy
  cases hy

theorem TagsIn.conv {env env' : Env} {k k' : Nat} {es : List (Nat × Id)} (h : TagsIn env' k k' es)
    (he : ∀ e r, env'.coll.get? e = some r → (∃ e, env.coll.get? e = some r) ∨ (k ≤ r ∧ r < k')) :
    TagsIn env k k' es := by
  intro x hx
  rcases h x hx with ⟨e, h⟩ | h
  · exact he e _ h
  · exact .inr h

theorem allEdges_child (c : Region) : allEdges ({ children := .one c } : Region) = allEdges c := by
  simp [allEdges_eq, allEdgesAll]

mutual

theorem fvT_tags (env : Env) (d : Nat) : (t : Term) →
    ∀ x ∈ allEdges (fvT env d t), ∃ e, env.coll.get? e = some x.1
  | .var y => fun x hx => by
    rw [allEdges_eq] at hx; simp [fvT, occ, allEdgesAll] at hx; exact occEdges_tags env y x hx
  | .agg a => fvA_tags env d a
  | .arith _ l r => fun x hx => by
    simp only [fvT, mem_allEdges_app] at hx
    exact hx.elim (fvT_tags env d l x) (fvT_tags env d r x)
  | .entity _ | .long _ | .decimal _ | .string _ | .bool _ | .context _ | .scope _ _ | .wildcard =>
    fun x hx => by simp [fvT, allEdges_eq, allEdgesAll] at hx

theorem fvA_tags (env : Env) (d : Nat) : (a : Aggregate) →
    ∀ x ∈ allEdges (fvA env d a), ∃ e, env.coll.get? e = some x.1
  | .count dom body | .sum _ dom body => fun x hx => by
    have := fvF_tags (hide env dom) d body x hx
    rwa [hide_coll] at this

theorem fvF_tags (env : Env) (d : Nat) : (φ : Formula) →
    ∀ x ∈ allEdges (fvF env d φ), ∃ e, env.coll.get? e = some x.1
  | .and φ ψ | .since φ _ ψ => fun x hx => by
    simp only [fvF, mem_allEdges_app] at hx
    exact hx.elim (fvF_tags env d φ x) (fvF_tags env d ψ x)
  | .not φ | .formerly _ φ | .previous _ φ => fvF_tags env d φ
  | .pred _ _ args => fvArgs_tags env d args
  | .cmp _ l r => fun x hx => by
    simp only [fvF, mem_allEdges_app] at hx
    exact hx.elim (fvT_tags env d l x) (fvT_tags env d r x)
  | .exist y φ => fun x hx => by simpa using fvF_tags _ d φ x hx
  | .tp y => fun x hx => by
    rw [allEdges_eq] at hx; simp [fvF, occ, allEdgesAll] at hx; exact occEdges_tags env y x hx

theorem fvArgs_tags (env : Env) (d : Nat) : (args : List (Path × Term)) →
    ∀ x ∈ allEdges (fvArgs env d args), ∃ e, env.coll.get? e = some x.1
  | [] => fun x hx => by simp [fvArgs, allEdges_eq, allEdgesAll] at hx
  | (_, t) :: args => fun x hx => by
    simp only [fvArgs, mem_allEdges_app] at hx
    exact hx.elim (fvT_tags env d t x) (fvArgs_tags env d args x)

end

theorem bArgs_tags (env : Env) (d : Nat) : (args : List (Path × Term)) →
    ∀ x ∈ allEdges (bArgs env d args), ∃ e, env.coll.get? e = some x.1
  | [] => fun x hx => by simp [bArgs, allEdges_eq, allEdgesAll] at hx
  | (_, t) :: args => fun x hx => by
    cases t
    case var y =>
      simp only [bArgs, mem_allEdges_app] at hx
      rcases hx with hx | hx
      · rw [allEdges_eq] at hx; simp [allEdgesAll] at hx; exact occEdges_tags env y x hx
      · exact bArgs_tags env d args x hx
    all_goals
      simp only [bArgs, mem_allEdges_app] at hx
      exact hx.elim (fvT_tags env d _ x) (bArgs_tags env d args x)

mutual

/-- A walk's edges carry the numbers its environment collects for, or of the rules it makes. -/
theorem bT_tags : (t : Term) → (env : Env) → (d k : Nat) →
    TagsIn env k (bT env d t k).1 (allEdges (bT env d t k).2)
  | .var y, env, d, k => fun x hx => by
    rw [allEdges_eq] at hx; simp [bT, occ, allEdgesAll] at hx; exact .inl (occEdges_tags env y x hx)
  | .agg a, env, d, k => bA_tags a env d k
  | .arith _ l r, env, d, k => by
    have h1 := bT_k env d l k
    have h2 := bT_k env d r (bT env d l k).1
    simp only [bT]
    exact ((bT_tags l env d k).mono (Nat.le_refl _) h2).app ((bT_tags r env d _).mono h1
        (Nat.le_refl _))
  | .entity _, _, _, _ | .long _, _, _, _ | .decimal _, _, _, _ | .string _, _, _, _
  | .bool _, _, _, _ | .context _, _, _, _ | .scope _ _, _, _, _ | .wildcard, _, _, _ =>
    fun x hx => by simp [bT, allEdges_eq, allEdgesAll] at hx

theorem bA_tags : (a : Aggregate) → (env : Env) → (d k : Nat) →
    TagsIn env k (bA env d a k).1 (allEdges (bA env d a k).2)
  | .count dom body, env, d, k | .sum _ dom body, env, d, k => by
    have hk1 := bindDom_k env (d + 1) dom k
    have h := bF_tags body (bindDom env (d + 1) dom k).1 (d + 1) (bindDom env (d + 1) dom k).2
    simp only [bA, allEdges_child]
    have : allEdges { (bF (bindDom env (d + 1) dom k).1 (d + 1) body (bindDom env (d + 1) dom
        k).2).2 with
        checks := Rope.app (bF (bindDom env (d + 1) dom k).1 (d + 1) body (bindDom env (d + 1) dom
            k).2).2.checks
          (domChecks (bindDom env (d + 1) dom k).1 (d + 1) dom) } =
        allEdges (bF (bindDom env (d + 1) dom k).1 (d + 1) body (bindDom env (d + 1) dom k).2).2
            := by
      simp [allEdges_eq]
    rw [this]
    exact (h.mono hk1 (Nat.le_refl _)).conv fun e r he => .inl ⟨e, by rwa [bindDom_coll] at he⟩

theorem bF_tags : (φ : Formula) → (env : Env) → (d k : Nat) →
    TagsIn env k (bF env d φ k).1 (allEdges (bF env d φ k).2)
  | .and φ ψ, env, d, k => by
    have h1 := bF_k env d φ k
    have h2 := bF_k env d ψ (bF env d φ k).1
    rw [bF_and]
    exact ((bF_tags φ env d k).mono (Nat.le_refl _) h2).app ((bF_tags ψ env d _).mono h1
        (Nat.le_refl _))
  | .not φ, env, d, k => by
    rw [bF_not]; simp only [allEdges_child]; exact bF_tags φ env (d + 1) k
  | .formerly _ φ, env, d, k | .previous _ φ, env, d, k => bF_tags φ env d k
  | .since φ _ ψ, env, d, k => by
    have h1 := bF_k env d ψ k
    have h2 := bF_k env (d + 1) φ (bF env d ψ k).1
    rw [bF_since]
    refine ((bF_tags ψ env d k).mono (Nat.le_refl _) h2).app ?_
    simp only [allEdges_child]
    exact (bF_tags φ env (d + 1) _).mono h1 (Nat.le_refl _)
  | .pred _ _ args, env, d, k => by
    rw [bF_pred]; exact fun x hx => .inl (bArgs_tags env d args x hx)
  | .tp y, env, d, k => by
    rw [bF_tp]; exact TagsIn.of_occ y rfl rfl
  | .cmp op l r, env, d, k => by
    cases hv : ruleVar op l r with
    | none =>
      have h1 := bT_k env d l k
      have h2 := bT_k env d r (bT env d l k).1
      rw [bF_cmp_none hv]
      exact ((bT_tags l env d k).mono (Nat.le_refl _) h2).app ((bT_tags r env d _).mono h1
          (Nat.le_refl _))
    | some x =>
      have hk := bF_cmp_k (env := env) (d := d) (k := k) hv
      have h2 := bT_k (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1
      rw [bF_cmp_some hv] at hk ⊢
      have hcol : ∀ (env' : Env), (∀ e, env'.coll.get? e = env.coll.get? e ∨
          env'.coll.get? e = (env.collect d k).coll.get? e) → ∀ e n, env'.coll.get? e = some n →
          (∃ e, env.coll.get? e = some n) ∨ (k ≤ n ∧ n < (bT (envR env d k x l) d r
            (bT (envL env d k x l) d l (k + 1)).1).1) := by
        intro env' h e r' he
        rcases h e with h | h <;> rw [h] at he
        · exact .inl ⟨e, he⟩
        · rw [Env.coll_collect] at he
          split at he
          · cases he; exact .inr ⟨Nat.le_refl _, by omega⟩
          · exact .inl ⟨e, he⟩
      refine TagsIn.app (TagsIn.app (TagsIn.of_nil rfl rfl) ?_) ?_
      · exact ((bT_tags l _ d (k + 1)).mono (Nat.le_succ k) (by omega)).conv (hcol _ fun e => by
          rw [envL_coll]; split <;> simp)
      · exact ((bT_tags r _ d _).mono (by omega) (Nat.le_refl _)).conv (hcol _ fun e => by
          rw [envR_coll]; split <;> simp)
  | .exist y φ, env, d, k => by
    have h1 := bF_k (env.insert y.name ⟨.bnd k, some d⟩) d φ (k + 1)
    rw [bF_exist]
    refine TagsIn.app ?_ (TagsIn.of_nil rfl rfl)
    exact ((bF_tags φ _ d (k + 1)).mono (Nat.le_succ k) (Nat.le_refl _)).conv fun e r he => .inl
        ⟨e, he⟩

end

end Tags

theorem bindDom_res_out (e : Nat) : ∀ (dom : List Binder) (env : Env) (k : Nat) (z : VarName),
    z ∉ dom.map (·.name) → (bindDom env e dom k).1.res z = env.res z
  | [], _, _, _, _ => rfl
  | b :: dom, env, k, z, hz => by
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    simp only [bindDom]
    rw [bindDom_res_out e dom _ _ z hz.2, Env.res_insert, ite_eq_right hz.1]

theorem bindDom_res_in (e : Nat) : ∀ (dom : List Binder) (env : Env) (k : Nat) (z : VarName),
    z ∈ dom.map (·.name) → ((bindDom env e dom k).1.res z).depth = some e
  | [], _, _, _, hz => by cases hz
  | b :: dom, env, k, z, hz => by
    simp only [bindDom]
    by_cases hz' : z ∈ dom.map (·.name)
    · exact bindDom_res_in e dom _ _ z hz'
    · simp only [List.map_cons, List.mem_cons] at hz
      rw [bindDom_res_out e dom _ _ z hz', Env.res_insert, ite_eq_left (hz.resolve_right hz')]

/-! ### The edges of the rule a walk collects for -/

section At

/-- The environment collects for `r` at depth `d`, and for `r` nowhere else. -/
def CollAt (env : Env) (d r : Nat) : Prop :=
  env.coll.get? d = some r ∧ ∀ e, env.coll.get? e = some r → e = d

theorem CollAt.insert {env : Env} {d r : Nat} (h : CollAt env d r) (x : VarName) (b : Bind) :
    CollAt (env.insert x b) d r := h

theorem CollAt.hide {env : Env} {d r : Nat} (h : CollAt env d r) (dom : List Binder) :
    CollAt (hide env dom) d r := by
  unfold CollAt; rw [hide_coll]; exact h

theorem CollAt.bindDom {env : Env} {d r : Nat} (h : CollAt env d r) (e : Nat) (dom : List Binder)
    (k : Nat) : CollAt (bindDom env e dom k).1 d r := by
  unfold CollAt; rw [bindDom_coll]; exact h

/-- Collecting at another depth, for a later rule, keeps collecting for `r` at `d`. -/
theorem CollAt.collect {env : Env} {d r : Nat} (h : CollAt env d r) {d' k : Nat} (hd : d ≠ d')
    (hk : r < k) : CollAt (env.collect d' k) d r := by
  refine ⟨by rw [Env.coll_collect, ite_eq_right hd]; exact h.1, fun e he => ?_⟩
  rw [Env.coll_collect] at he
  split at he
  · cases he; omega
  · exact h.2 e he

theorem CollAt.envL {env : Env} {d r : Nat} (h : CollAt env d r) {d' k : Nat} (hd : d ≠ d')
    (hk : r < k) (x : VarName) (l : Term) : CollAt (envL env d' k x l) d r := by
  unfold Fast.envL; split
  · exact h.collect hd hk
  · exact h

theorem CollAt.envR {env : Env} {d r : Nat} (h : CollAt env d r) {d' k : Nat} (hd : d ≠ d')
    (hk : r < k) (x : VarName) (l : Term) : CollAt (envR env d' k x l) d r := by
  unfold Fast.envR; split
  · exact h
  · exact h.collect hd hk

/-- The edges for `r` of the variables `V`. -/
def AtD (env : Env) (d : Nat) (V : List VarName) (p : Id) : Prop :=
  ∃ y ∈ V, p = (env.res y).id ∧ (env.res y).depth = some d

theorem AtD_append {env : Env} {d : Nat} {V W : List VarName} {p : Id} :
    AtD env d (V ++ W) p ↔ AtD env d V p ∨ AtD env d W p := by
  simp only [AtD, List.mem_append]
  constructor
  · rintro ⟨y, hy | hy, h⟩
    · exact .inl ⟨y, hy, h⟩
    · exact .inr ⟨y, hy, h⟩
  · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact ⟨y, .inl hy, h⟩
    · exact ⟨y, .inr hy, h⟩

/-- Binders that are not at depth `d` drop out. -/
theorem AtD_hidden {env env' : Env} {d : Nat} {V : List VarName} {hidden : VarName → Bool}
    (hh : ∀ y, hidden y = true → (env'.res y).depth ≠ some d)
    (hs : ∀ y, hidden y = false → env'.res y = env.res y) {p : Id} :
    AtD env' d V p ↔ AtD env d (V.filter fun y => !hidden y) p := by
  simp only [AtD, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨y, hy, rfl, hd⟩
    cases h : hidden y
    · exact ⟨y, ⟨hy, h⟩, by rw [hs y h], by rw [← hs y h]; exact hd⟩
    · exact absurd hd (hh y h)
  · rintro ⟨y, ⟨hy, h⟩, rfl, hd⟩
    exact ⟨y, hy, by rw [hs y h], by rw [hs y h]; exact hd⟩

/-- An occurrence is an edge for `r` exactly when its binder is at `d`. -/
theorem occEdges_at {env : Env} {d r : Nat} (h : CollAt env d r) (x : VarName) (p : Id) :
    (r, p) ∈ (occEdges env x).toList ↔ AtD env d [x] p := by
  simp only [AtD, List.mem_singleton, exists_eq_left, occEdges]
  cases hd : (env.res x).depth with
  | none => simp
  | some e =>
    simp only [Option.some.injEq]
    cases hc : env.coll.get? e with
    | none =>
      simp only [Rope.toList_nil, List.not_mem_nil, false_iff, not_and]
      rintro - rfl; rw [h.1] at hc; cases hc
    | some r' =>
      simp only [Rope.toList_one, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, h.2 e hc⟩
      · rintro ⟨rfl, rfl⟩; rw [h.1] at hc; cases hc; exact ⟨rfl, rfl⟩

theorem allEdges_occ (env : Env) (d : Nat) (b : Bool) (x : VarName) :
    allEdges (occ env d b x) = (occEdges env x).toList := by
  simp [allEdges_eq, occ, allEdgesAll]

mutual

theorem fvT_at {env : Env} {d r : Nat} (h : CollAt env d r) (d' : Nat) : (t : Term) → ∀ p,
    ((r, p) ∈ allEdges (fvT env d' t) ↔ AtD env d t.fv p)
  | .var y, p => by simp only [fvT, allEdges_occ, Term.fv]; exact occEdges_at h y p
  | .agg a, p => fvA_at h d' a p
  | .arith _ l r', p => by
    simp only [fvT, mem_allEdges_app, Term.fv, AtD_append, fvT_at h d' l p, fvT_at h d' r' p]
  | .entity _, p | .long _, p | .decimal _, p | .string _, p | .bool _, p | .context _, p
  | .scope _ _, p | .wildcard, p => by simp [fvT, allEdges_eq, allEdgesAll, Term.fv, AtD]

theorem fvA_at {env : Env} {d r : Nat} (h : CollAt env d r) (d' : Nat) : (a : Aggregate) → ∀ p,
    ((r, p) ∈ allEdges (fvA env d' a) ↔ AtD env d a.fv p)
  | .count dom body, p | .sum _ dom body, p => by
    simp only [fvA, Aggregate.fv]
    rw [fvF_at (h.hide dom) d' body p, AtD_hidden (env := env)
      (hidden := fun y => (dom.map (·.name)).contains y)
      (fun y hy => by rw [hide_res]; simp_all) (fun y hy => by rw [hide_res]; simp_all)]

theorem fvF_at {env : Env} {d r : Nat} (h : CollAt env d r) (d' : Nat) : (φ : Formula) → ∀ p,
    ((r, p) ∈ allEdges (fvF env d' φ) ↔ AtD env d φ.fv p)
  | .and φ ψ, p | .since φ _ ψ, p => by
    simp only [fvF, mem_allEdges_app, Formula.fv, AtD_append, fvF_at h d' φ p, fvF_at h d' ψ p]
  | .not φ, p | .formerly _ φ, p | .previous _ φ, p => fvF_at h d' φ p
  | .pred _ _ args, p => fvArgs_at h d' args p
  | .cmp _ l r', p => by
    simp only [fvF, mem_allEdges_app, Formula.fv, AtD_append, fvT_at h d' l p, fvT_at h d' r' p]
  | .exist x φ, p => by
    simp only [fvF, Formula.fv]
    rw [fvF_at (h.insert _ _) d' φ p, AtD_hidden (env := env) (hidden := fun y => y == x.name)
      (fun y hy => by rw [Env.res_insert]; simp_all) (fun y hy => by rw [Env.res_insert]; simp_all)]
    rfl
  | .tp y, p => by simp only [fvF, allEdges_occ, Formula.fv]; exact occEdges_at h y p

theorem fvArgs_at {env : Env} {d r : Nat} (h : CollAt env d r) (d' : Nat) :
    (args : List (Path × Term)) → ∀ p,
    ((r, p) ∈ allEdges (fvArgs env d' args) ↔ AtD env d (Formula.argsFv args) p)
  | [], p => by simp [fvArgs, allEdges_eq, allEdgesAll, Formula.argsFv, AtD]
  | (_, t) :: args, p => by
    simp only [fvArgs, mem_allEdges_app, Formula.argsFv, AtD_append, fvT_at h d' t p,
      fvArgs_at h d' args p]

end

theorem bArgs_at {env : Env} {d r : Nat} (h : CollAt env d r) (d' : Nat) :
    (args : List (Path × Term)) → ∀ p,
    ((r, p) ∈ allEdges (bArgs env d' args) ↔ AtD env d (Formula.argsFv args) p)
  | [], p => by simp [bArgs, allEdges_eq, allEdgesAll, Formula.argsFv, AtD]
  | (_, t) :: args, p => by
    cases t
    case var y =>
      simp only [bArgs, mem_allEdges_app, Formula.argsFv, Term.fv, AtD_append, bArgs_at h d' args p]
      rw [← occEdges_at h y p]
      simp [allEdges_eq, allEdgesAll]
    all_goals
      simp only [bArgs, mem_allEdges_app, Formula.argsFv, AtD_append, fvT_at h d' _ p,
        bArgs_at h d' args p]

mutual

/-- The edges for the rule collecting at `d` are the variables bound at `d`. -/
theorem bT_at : (t : Term) → (env : Env) → (d' k d r : Nat) → CollAt env d r → r < k → d ≤ d' →
    ∀ p, ((r, p) ∈ allEdges (bT env d' t k).2 ↔ AtD env d t.fv p)
  | .var y, env, d', k, d, r, h, _, _, p => by
    simp only [bT, allEdges_occ, Term.fv]; exact occEdges_at h y p
  | .agg a, env, d', k, d, r, h, hk, hd, p => bA_at a env d' k d r h hk hd p
  | .arith _ l r', env, d', k, d, r, h, hk, hd, p => by
    have h1 := bT_k env d' l k
    have h2 := bT_at r' env d' (bT env d' l k).1 d r h (by omega) hd p
    simp only [bT, mem_allEdges_app, Term.fv, AtD_append, bT_at l env d' k d r h hk hd p, h2]
  | .entity _, _, _, _, _, _, _, _, _, p | .long _, _, _, _, _, _, _, _, _, p
  | .decimal _, _, _, _, _, _, _, _, _, p | .string _, _, _, _, _, _, _, _, _, p
  | .bool _, _, _, _, _, _, _, _, _, p | .context _, _, _, _, _, _, _, _, _, p
  | .scope _ _, _, _, _, _, _, _, _, _, p | .wildcard, _, _, _, _, _, _, _, _, p => by
    simp [bT, allEdges_eq, allEdgesAll, Term.fv, AtD]

theorem bA_at : (a : Aggregate) → (env : Env) → (d' k d r : Nat) → CollAt env d r → r < k → d ≤ d' →
    ∀ p, ((r, p) ∈ allEdges (bA env d' a k).2 ↔ AtD env d a.fv p)
  | .count dom body, env, d', k, d, r, h, hk, hd, p | .sum _ dom body, env, d', k, d, r, h, hk,
      hd, p => by
    have hk1 := bindDom_k env (d' + 1) dom k
    simp only [bA, allEdges_child]
    have he : allEdges { (bF (bindDom env (d' + 1) dom k).1 (d' + 1) body (bindDom env (d' + 1)
        dom k).2).2 with
        checks := Rope.app (bF (bindDom env (d' + 1) dom k).1 (d' + 1) body
          (bindDom env (d' + 1) dom k).2).2.checks (domChecks (bindDom env (d' + 1) dom k).1 (d' +
              1) dom) } =
        allEdges (bF (bindDom env (d' + 1) dom k).1 (d' + 1) body (bindDom env (d' + 1) dom
            k).2).2 := by
      simp [allEdges_eq]
    rw [he, bF_at body _ (d' + 1) _ d r (h.bindDom _ _ _) (by omega) (by omega) p, Aggregate.fv,
      AtD_hidden (env := env) (hidden := fun y => (dom.map (·.name)).contains y)
        (fun y hy => by rw [bindDom_res_in _ dom env k y (by simpa using hy)]; simp; omega)
        (fun y hy => bindDom_res_out _ dom env k y (by simpa using hy))]

theorem bF_at : (φ : Formula) → (env : Env) → (d' k d r : Nat) → CollAt env d r → r < k → d < d' →
    ∀ p, ((r, p) ∈ allEdges (bF env d' φ k).2 ↔ AtD env d φ.fv p)
  | .and φ ψ, env, d', k, d, r, h, hk, hd, p => by
    have h1 := bF_k env d' φ k
    rw [bF_and]
    have h2 := bF_at ψ env d' (bF env d' φ k).1 d r h (by omega) hd p
    simp only [mem_allEdges_app, Formula.fv, AtD_append, bF_at φ env d' k d r h hk hd p, h2]
  | .not φ, env, d', k, d, r, h, hk, hd, p => by
    rw [bF_not]; simp only [allEdges_child, Formula.fv]; exact bF_at φ env (d' + 1) k d r h hk (by
        omega) p
  | .formerly _ φ, env, d', k, d, r, h, hk, hd, p | .previous _ φ, env, d', k, d, r, h, hk, hd, p =>
    bF_at φ env d' k d r h hk hd p
  | .since φ _ ψ, env, d', k, d, r, h, hk, hd, p => by
    have h1 := bF_k env d' ψ k
    rw [bF_since]
    have h2 := bF_at φ env (d' + 1) (bF env d' ψ k).1 d r h (by omega) (by omega) p
    simp only [mem_allEdges_app, allEdges_child, Formula.fv, AtD_append,
      bF_at ψ env d' k d r h hk hd p, h2]
    exact or_comm
  | .pred _ _ args, env, d', k, d, r, h, _, _, p => by
    rw [bF_pred]; exact bArgs_at h d' args p
  | .tp y, env, d', k, d, r, h, _, _, p => by
    rw [bF_tp]; simp only [Formula.fv]
    rw [← occEdges_at h y p]; simp [allEdges_eq, allEdgesAll]
  | .cmp op l r', env, d', k, d, r, h, hk, hd, p => by
    simp only [Formula.fv, AtD_append]
    cases hv : ruleVar op l r' with
    | none =>
      have h1 := bT_k env d' l k
      rw [bF_cmp_none hv]
      have h2 := bT_at r' env d' (bT env d' l k).1 d r h (by omega) (by omega) p
      simp only [mem_allEdges_app, bT_at l env d' k d r h hk (by omega) p, h2]
    | some x =>
      have hk' := bF_cmp_k (env := env) (d := d') (k := k) hv
      rw [bF_cmp_some hv] at hk' ⊢
      have hl := bT_at l (envL env d' k x l) d' (k + 1) d r (h.envL (by omega) hk x l) (by omega)
          (by omega) p
      have hr := bT_at r' (envR env d' k x l) d' (bT (envL env d' k x l) d' l (k + 1)).1 d r
        (h.envR (by omega) hk x l) (by omega) (by omega) p
      simp only [AtD, envL_res, envR_res] at hl hr
      simp only [mem_allEdges_app, hl, hr, AtD]
      simp [allEdges_eq, allEdgesAll]
  | .exist y φ, env, d', k, d, r, h, hk, hd, p => by
    rw [bF_exist]
    simp only [mem_allEdges_app, Formula.fv]
    rw [bF_at φ _ d' (k + 1) d r (h.insert _ _) (by omega) hd p, AtD_hidden (env := env)
      (hidden := fun z => z == y.name)
      (fun z hz => by simp at hz; subst hz; rw [Env.res_insert, ite_eq_left rfl]; simp; omega)
      (fun z hz => by rw [Env.res_insert, ite_eq_right (by simpa using hz)])]
    simp [allEdges_eq, allEdgesAll]
    rfl

end

end At

/-! ### The table satisfies `GoodF` -/

section Good

theorem CollLt.mono {env : Env} {k k' : Nat} (h : CollLt env k) (hk : k ≤ k') : CollLt env k' :=
  fun e r he => Nat.lt_of_lt_of_le (h e r he) hk

theorem CollLt.collect {env : Env} {k : Nat} (h : CollLt env k) (d : Nat) :
    CollLt (env.collect d k) (k + 1) := by
  intro e r he
  rw [Env.coll_collect] at he
  split at he
  · cases he; omega
  · exact Nat.lt_succ_of_lt (h e r he)

theorem CollLt.envL {env : Env} {k : Nat} (h : CollLt env k) (d : Nat) (x : VarName) (l : Term) :
    CollLt (envL env d k x l) (k + 1) := by
  unfold Fast.envL; split
  · exact h.collect d
  · exact h.mono (Nat.le_succ k)

theorem CollLt.envR {env : Env} {k : Nat} (h : CollLt env k) (d : Nat) (x : VarName) (l : Term) :
    CollLt (envR env d k x l) (k + 1) := by
  unfold Fast.envR; split
  · exact h.mono (Nat.le_succ k)
  · exact h.collect d

/-- The premises of the rules made in `[k, k')` are the walk's edges. -/
def TblOn (tbl : Nat → List Id) (k k' : Nat) (es : List (Nat × Id)) : Prop :=
  ∀ r, k ≤ r → r < k' → ∀ p, p ∈ tbl r ↔ (r, p) ∈ es

/-- The part of the table for a sub-walk, the other parts' edges carrying other numbers. -/
theorem TblOn.sub {k k' a b : Nat} {es : List (Nat × Id)} (h : TblOn tbl k k' es)
    (es₁ es₂ : List (Nat × Id)) (hes : ∀ x, x ∈ es ↔ x ∈ es₁ ∨ x ∈ es₂) (hab : k ≤ a ∧ b ≤ k')
    (h₂ : ∀ r p, a ≤ r → r < b → (r, p) ∉ es₂) : TblOn tbl a b es₁ := by
  intro r h1 h2 p
  rw [h r (by omega) (by omega) p, hes]
  exact ⟨fun h => h.resolve_right (h₂ r p h1 h2), .inl⟩

mutual

theorem bT_good : (t : Term) → (env : Env) → (d k : Nat) → CollLt env k →
    TblOn tbl k (bT env d t k).1 (allEdges (bT env d t k).2) → GoodT tbl env d t k
  | .agg a, env, d, k, hc, ht => bA_good a env d k hc ht
  | .arith _ l r, env, d, k, hc, ht => by
    have h1 := bT_k env d l k
    have h2 := bT_k env d r (bT env d l k).1
    simp only [bT] at ht
    refine ⟨bT_good l env d k hc (ht.sub _ (allEdges (bT env d r (bT env d l k).1).2)
      (fun x => mem_allEdges_app _ _) ⟨Nat.le_refl _, h2⟩ fun r' p hr1 hr2 => ?_),
      bT_good r env d _ (hc.mono h1) (ht.sub _ (allEdges (bT env d l k).2)
        (fun x => (mem_allEdges_app _ _).trans or_comm) ⟨h1, Nat.le_refl _⟩ fun r' p hr1 hr2 => ?_)⟩
    · intro hm
      rcases bT_tags r env d _ _ hm with ⟨e, he⟩ | ⟨h3, -⟩
      · have := hc e _ he; simp at this; omega
      · simp at h3; omega
    · intro hm
      rcases bT_tags l env d k _ hm with ⟨e, he⟩ | ⟨-, h3⟩
      · have := hc e _ he; simp at this; omega
      · simp at h3; omega
  | .var _, _, _, _, _, _ | .entity _, _, _, _, _, _ | .long _, _, _, _, _, _
  | .decimal _, _, _, _, _, _ | .string _, _, _, _, _, _ | .bool _, _, _, _, _, _
  | .context _, _, _, _, _, _ | .scope _ _, _, _, _, _, _ | .wildcard, _, _, _, _, _ => by
    simp [GoodT]

theorem bA_good : (a : Aggregate) → (env : Env) → (d k : Nat) → CollLt env k →
    TblOn tbl k (bA env d a k).1 (allEdges (bA env d a k).2) → GoodA tbl env d a k
  | .count dom body, env, d, k, hc, ht | .sum _ dom body, env, d, k, hc, ht => by
    have hk1 := bindDom_k env (d + 1) dom k
    simp only [GoodA]
    refine bF_good body _ (d + 1) _ (fun e r he => by
      rw [bindDom_coll] at he; exact Nat.lt_of_lt_of_le (hc e r he) hk1) ?_
    intro r h1 h2 p
    simp only [bA, allEdges_child] at ht
    rw [ht r (by omega) h2 p]
    simp [allEdges_eq]

/-- The premise table is `GoodF` when it holds each rule's edges. -/
theorem bF_good : (φ : Formula) → (env : Env) → (d k : Nat) → CollLt env k →
    TblOn tbl k (bF env d φ k).1 (allEdges (bF env d φ k).2) → GoodF tbl env d φ k
  | .and φ ψ, env, d, k, hc, ht => by
    have h1 := bF_k env d φ k
    have h2 := bF_k env d ψ (bF env d φ k).1
    rw [bF_and] at ht
    refine ⟨bF_good φ env d k hc (ht.sub _ (allEdges (bF env d ψ (bF env d φ k).1).2)
      (fun x => mem_allEdges_app _ _) ⟨Nat.le_refl _, h2⟩ fun r' p hr1 hr2 hm => ?_),
      bF_good ψ env d _ (hc.mono h1) (ht.sub _ (allEdges (bF env d φ k).2)
        (fun x => (mem_allEdges_app _ _).trans or_comm) ⟨h1, Nat.le_refl _⟩ fun r' p hr1 hr2 hm =>
            ?_)⟩
    · rcases bF_tags ψ env d _ _ hm with ⟨e, he⟩ | ⟨h3, -⟩
      · have := hc e _ he; simp at this; omega
      · simp at h3; omega
    · rcases bF_tags φ env d k _ hm with ⟨e, he⟩ | ⟨-, h3⟩
      · have := hc e _ he; simp at this; omega
      · simp at h3; omega
  | .not φ, env, d, k, hc, ht => by
    rw [bF_not] at ht; simp only [allEdges_child] at ht
    exact bF_good φ env (d + 1) k hc ht
  | .formerly _ φ, env, d, k, hc, ht | .previous _ φ, env, d, k, hc, ht => bF_good φ env d k hc ht
  | .since φ _ ψ, env, d, k, hc, ht => by
    have h1 := bF_k env d ψ k
    have h2 := bF_k env (d + 1) φ (bF env d ψ k).1
    rw [bF_since] at ht
    refine ⟨bF_good ψ env d k hc (ht.sub _ (allEdges (bF env (d + 1) φ (bF env d ψ k).1).2)
      (fun x => by rw [mem_allEdges_app, allEdges_child]) ⟨Nat.le_refl _, h2⟩ fun r' p hr1 hr2 hm
          => ?_),
      bF_good φ env (d + 1) _ (hc.mono h1) (ht.sub _ (allEdges (bF env d ψ k).2)
        (fun x => by rw [mem_allEdges_app, allEdges_child]; exact or_comm) ⟨h1, Nat.le_refl _⟩
        fun r' p hr1 hr2 hm => ?_)⟩
    · rcases bF_tags φ env (d + 1) _ _ hm with ⟨e, he⟩ | ⟨h3, -⟩
      · have := hc e _ he; simp at this; omega
      · simp at h3; omega
    · rcases bF_tags ψ env d k _ hm with ⟨e, he⟩ | ⟨-, h3⟩
      · have := hc e _ he; simp at this; omega
      · simp at h3; omega
  | .pred _ _ _, _, _, _, _, _ | .tp _, _, _, _, _, _ => by simp [GoodF]
  | .cmp op l r, env, d, k, hc, ht => by
    cases hv : ruleVar op l r with
    | none =>
      rw [GoodF_cmp_none hv]
      have h1 := bT_k env d l k
      have h2 := bT_k env d r (bT env d l k).1
      rw [bF_cmp_none hv] at ht
      refine ⟨bT_good l env d k hc (ht.sub _ (allEdges (bT env d r (bT env d l k).1).2)
        (fun x => mem_allEdges_app _ _) ⟨Nat.le_refl _, h2⟩ fun r' p hr1 hr2 hm => ?_),
        bT_good r env d _ (hc.mono h1) (ht.sub _ (allEdges (bT env d l k).2)
          (fun x => (mem_allEdges_app _ _).trans or_comm) ⟨h1, Nat.le_refl _⟩ fun r' p hr1 hr2 hm
              => ?_)⟩
      · rcases bT_tags r env d _ _ hm with ⟨e, he⟩ | ⟨h3, -⟩
        · have := hc e _ he; simp at this; omega
        · simp at h3; omega
      · rcases bT_tags l env d k _ hm with ⟨e, he⟩ | ⟨-, h3⟩
        · have := hc e _ he; simp at this; omega
        · simp at h3; omega
    | some x =>
      rw [GoodF_cmp_some hv]
      have hk := bF_cmp_k (env := env) (d := d) (k := k) hv
      have h2 := bT_k (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1
      rw [bF_cmp_some hv] at ht hk
      have hrule : allEdges ({ rules := .one ((env.res x).id, k) } : Region) = [] := by
        simp [allEdges_eq, allEdgesAll]
      have hes : ∀ y, y ∈ allEdges ((({ rules := .one ((env.res x).id, k) } : Region).app
            (bT (envL env d k x l) d l (k + 1)).2).app (bT (envR env d k x l) d r
              (bT (envL env d k x l) d l (k + 1)).1).2) ↔
          y ∈ allEdges (bT (envL env d k x l) d l (k + 1)).2 ∨
            y ∈ allEdges (bT (envR env d k x l) d r (bT (envL env d k x l) d l (k + 1)).1).2 := by
        intro y; simp [hrule]
      have hcL := hc.envL d x l
      have hcR := hc.envR d x l
      -- A sub-walk's edges carry its own rules' numbers, or its environment's, which are below
      -- `k`, or `k` itself on the value side.
      have tagL := bT_tags l (envL env d k x l) d (k + 1)
      have tagR := bT_tags r (envR env d k x l) d (bT (envL env d k x l) d l (k + 1)).1
      refine ⟨fun p => ?_, bT_good l _ d (k + 1) hcL (ht.sub _ _ hes ⟨Nat.le_succ k, hk.2⟩
        fun r' p hr1 hr2 hm => ?_), bT_good r _ d _ (hcR.mono hk.1) (ht.sub _ _ (fun y =>
          (hes y).trans or_comm) ⟨by omega, Nat.le_refl _⟩ fun r' p hr1 hr2 hm => ?_)⟩
      · rw [ht k (Nat.le_refl _) (by omega) p, hes]
        cases hvl : valueLeft x l
        · -- The value side is the right operand.
          have hCR : CollAt (envR env d k x l) d k := by
            unfold Fast.envR; simp only [hvl, Bool.false_eq_true, ite_false]
            exact ⟨by rw [Env.coll_collect, ite_eq_left rfl], fun e he => by
              rw [Env.coll_collect] at he; split at he
              · assumption
              · have := hc e k he; omega⟩
          have hR := bT_at r _ d (bT (envL env d k x l) d l (k + 1)).1 d k hCR
            (by have := hk.1; omega) (Nat.le_refl _) p
          simp only [AtD, envR_res] at hR
          rw [hR, valueSide_of_right hvl]
          constructor
          · rintro (hm | hm)
            · exfalso
              rcases tagL _ hm with ⟨e, he⟩ | ⟨h3, -⟩
              · unfold Fast.envL at he; simp only [hvl, Bool.false_eq_true, ite_false] at he
                have := hc e k he; simp at this
              · simp at h3; omega
            · exact hm
          · exact .inr
        · -- The value side is the left operand.
          have hCL : CollAt (envL env d k x l) d k := by
            unfold Fast.envL; simp only [hvl, ite_true]
            exact ⟨by rw [Env.coll_collect, ite_eq_left rfl], fun e he => by
              rw [Env.coll_collect] at he; split at he
              · assumption
              · have := hc e k he; omega⟩
          have hL := bT_at l _ d (k + 1) d k hCL (by omega) (Nat.le_refl _) p
          simp only [AtD, envL_res] at hL
          rw [hL, valueSide_of_left hvl]
          constructor
          · rintro (hm | hm)
            · exact hm
            · exfalso
              rcases tagR _ hm with ⟨e, he⟩ | ⟨h3, -⟩
              · unfold Fast.envR at he; simp only [hvl, ite_true] at he
                have := hc e k he; simp at this
              · have := hk.1; simp at h3; omega
          · exact .inl
      · rcases tagR _ hm with ⟨e, he⟩ | ⟨h3, -⟩
        · have := hcR e _ he; simp at this; omega
        · simp at h3; omega
      · rcases tagL _ hm with ⟨e, he⟩ | ⟨-, h3⟩
        · have := hcL e _ he; simp at this; omega
        · simp at h3; omega
  | .exist y φ, env, d, k, hc, ht => by
    rw [bF_exist] at ht
    simp only [GoodF]
    refine bF_good φ _ d (k + 1) (fun e r he => Nat.lt_succ_of_lt (hc e r he)) ?_
    intro r h1 h2 p
    rw [ht r (by omega) h2 p]
    simp [allEdges_eq, allEdgesAll, mem_allEdgesAll_cat]

end

end Good

/-! ### The table `fastIsSafeB` builds -/

theorem modify_bang (xs : Array (List Id)) (i j : Nat) (f : List Id → List Id) (hj : j < xs.size) :
    (xs.modify i f)[j]! = if i = j then f xs[j]! else xs[j]! := by
  rw [bang_eq, bang_eq, Array.getElem?_modify]
  have : xs[j]? = some xs[j] := by simp [hj]
  rw [this]; split <;> simp

theorem addAll_spec : ∀ (es : List (Nat × Id)) (t : Array (List Id)),
    (es.foldl (fun t (x : Nat × Id) => t.modify x.1 (x.2 :: ·)) t).size = t.size ∧
    ∀ r, r < t.size → ∀ p,
      p ∈ (es.foldl (fun t (x : Nat × Id) => t.modify x.1 (x.2 :: ·)) t)[r]! ↔ p ∈ t[r]! ∨ (r, p)
          ∈ es
  | [], t => ⟨rfl, by simp⟩
  | (r', p') :: es, t => by
    obtain ⟨h1, h2⟩ := addAll_spec es (t.modify r' (p' :: ·))
    refine ⟨by simpa using h1, fun r hr p => ?_⟩
    simp only [List.foldl_cons]
    rw [h2 r (by simpa using hr) p, modify_bang t r' r _ hr]
    by_cases h : r' = r
    · subst h
      simp only [ite_true, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
    · simp [h, Ne.symm h]

mutual

/-- `Region.addEdges` adds every edge of the region and of the regions below it. -/
theorem addEdges_spec : (R : Region) → (t : Array (List Id)) →
    (R.addEdges t).size = t.size ∧ ∀ r, r < t.size → ∀ p,
      p ∈ (R.addEdges t)[r]! ↔ p ∈ t[r]! ∨ (r, p) ∈ allEdges R
  | ⟨f, rl, c, edges, children⟩, t => by
    have hfold : edges.foldl (fun t (x : Nat × Id) => t.modify x.1 (x.2 :: ·)) t =
        edges.toList.foldl (fun t (x : Nat × Id) => t.modify x.1 (x.2 :: ·)) t := Rope.foldl_eq _
            _ _
    obtain ⟨a1, a2⟩ := addAll_spec edges.toList t
    obtain ⟨b1, b2⟩ := addEdgesAll_spec children
      (edges.foldl (fun t (x : Nat × Id) => t.modify x.1 (x.2 :: ·)) t)
    rw [hfold] at b1 b2
    refine ⟨?_, fun r hr p => ?_⟩
    · simp only [Region.addEdges]; rw [hfold, b1, a1]
    · simp only [Region.addEdges, allEdges, List.mem_append]
      rw [hfold, b2 r (by rw [a1]; exact hr) p, a2 r hr p, or_assoc]

theorem addEdgesAll_spec : (ch : Rope Region) → (t : Array (List Id)) →
    (Region.addEdgesAll t ch).size = t.size ∧ ∀ r, r < t.size → ∀ p,
      p ∈ (Region.addEdgesAll t ch)[r]! ↔ p ∈ t[r]! ∨ (r, p) ∈ allEdgesAll ch
  | .nil, t => ⟨rfl, by simp [Region.addEdgesAll, allEdgesAll]⟩
  | .one R, t => by simpa [Region.addEdgesAll, allEdgesAll] using addEdges_spec R t
  | .app a b, t => by
    obtain ⟨a1, a2⟩ := addEdgesAll_spec a t
    obtain ⟨b1, b2⟩ := addEdgesAll_spec b (Region.addEdgesAll t a)
    refine ⟨by simp only [Region.addEdgesAll]; rw [b1, a1], fun r hr p => ?_⟩
    simp only [Region.addEdgesAll, allEdgesAll, List.mem_append]
    rw [b2 r (by rw [a1]; exact hr) p, a2 r hr p, or_assoc]

end

/-- The table `fastIsSafeB` builds has, for each rule, its premises. -/
theorem table_good (φ : Formula) :
    GoodF (fun r => ((bF {} 0 φ 0).2.addEdges (Array.replicate (bF {} 0 φ 0).1 []))[r]!) {} 0 φ 0
        := by
  refine bF_good φ {} 0 0 (fun e r he => by
    simp only [Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_emptyc] at he; cases he) fun r _ hr p => ?_
  rw [(addEdges_spec _ _).2 r (by simpa using hr) p]
  simp [hr]

/-- The regions of a leaf pass their checks exactly when the leaf is safe. -/
theorem regionOK_isSafe (φ : Formula) (hg : GoodF tbl {} 0 φ 0) :
    RegionOK tbl (fun _ => none) 0 (bF {} 0 φ 0).2 ↔ φ.IsSafe := by
  rw [RegionOK_iff]
  have HL : ∀ i l, ext tbl (fun _ => none) 0 (bF {} 0 φ 0).2 i = some l → l ≤ 0 := by
    intro i l h
    rcases ext_eq h with h | ⟨-, rfl⟩
    · cases h
    · exact Nat.le_refl _
  have := bF_safe φ {} 0 0 WF.empty hg (ext tbl (fun _ => none) 0 (bF {} 0 φ 0).2) (fun _ => False)
    (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)) HL
    (fun _ h => h.elim)
    (fun i hi _ => Cl.mono (fun j hj => by simp at hj) (fun _ h => h) (fun _ h => h) (ext_isSome.1
        hi))
    (fun i h => ext_isSome.2 (Cl.idem (Cl.mono (fun j hj => ext_isSome.1 hj) (fun _ h => h) (fun _
        h => h) h)))
  rw [this]
  simp [FvOK, Formula.IsSafe]

/-- **The near-linear check decides safety.** -/
theorem fastIsSafeB_iff (φ : Formula) : fastIsSafeB φ = true ↔ φ.IsSafe := by
  show solve (fun r => ((bF {} 0 φ 0).2.addEdges (Array.replicate (bF {} 0 φ 0).1 []))[r]!) {} 0
    (bF {} 0 φ 0).2 = true ↔ _
  rw [solve_iff]
  have : ({} : Levels).get? = fun _ => none := funext Levels.get?_empty
  rw [this]
  exact regionOK_isSafe φ (table_good φ)

/-- It agrees with `isSafeB`. -/
theorem fastIsSafeB_eq_isSafeB (φ : Formula) : fastIsSafeB φ = Dogwood.Eval.isSafeB φ := by
  have h1 := fastIsSafeB_iff φ
  have h2 := isSafeB_iff φ
  cases ha : fastIsSafeB φ <;> cases hb : Dogwood.Eval.isSafeB φ <;> simp_all


end Dogwood.Thm.Fast
