import Dogwood.Frontend.Types
import Dogwood.Frontend.Index

/-!
# The actions a rule's action scope reaches

The crate's `scope_target_actions` (`cedarify/schema_augment.rs`): the concrete actions a hoisted
field attaches to, resolved against the action schema as Cedar parsed it (the fragment, before
compilation).

* `action == A` gives `A` alone, without its members;
* `action in A` and `action in [A, …]` give each listed action and every action that is,
  transitively, a member of it (`memberOf`); a member's parent written `Action::"G"` (or with no
  type) lives in the member's own namespace, a parent written `Ns::Action::"G"` in `Ns`;
* a bare `action` gives every action the schema declares.

An action the schema declares but that cannot receive a request (a pure group: no principal or no
resource type) is then dropped; an action it does not declare is kept, so that augmentation
reports it. The result is sorted and free of duplicates.

The crate computes the descendants with a worklist; here they are the closure of the listed
actions under "is a member of", computed by expanding the set once per declared action (plus one),
which reaches the fixpoint (`Dogwood.Thm.Frontend.Cedarify.mem_closure`). The compiled code
computes the same expansions incrementally, stopping at the fixpoint (`closureImpl`).
-/

namespace Dogwood.Frontend.Cedarify

open CedarSchema

/-- An action as `(namespace, id)`: the namespace as text, `""` at the root. -/
abbrev ActionKey := String × String

/-- The text of a fragment's namespace key, `""` for the root namespace. -/
def nsText : Option String → String
  | none => ""
  | some n => n

/-- The fragment key of a namespace written as text (crate `ns_key`). -/
def nsKey (ns : String) : Option String := if ns.isEmpty then none else some ns

/-- Every action the fragment declares, with its declaration, in the fragment's order. -/
def actionDefs (f : Fragment) : List (ActionKey × ActionDef) :=
  f.flatMap fun (k, ns) => ns.actions.map fun (id, a) => ((nsText k, id), a)

/-- The declaration of an action: its namespace's, then its own (crate `action_is_declared`). -/
def findAction? (f : Fragment) (a : ActionKey) : Option ActionDef :=
  (f.lookup (nsKey a.1)).bind fun ns => ns.actions.lookup a.2

/-- The schema declares the action. -/
def isDeclared (f : Fragment) (a : ActionKey) : Bool := (findAction? f a).isSome

/-- The action can receive a request: it applies to at least one principal type and one resource
type (crate `action_is_appliable`). -/
def isAppliable (f : Fragment) (a : ActionKey) : Bool :=
  match findAction? f a with
  | some d => match d.appliesTo with
    | some s => !s.principalTypes.isEmpty && !s.resourceTypes.isEmpty
    | none => false
  | none => false

/-- The namespace of the parent a `memberOf` entry names, for a member declared in namespace
`ns`: the namespace of the entry's entity type when that is qualified, `ns` otherwise. -/
def parentNamespace (ns : String) (m : ActionUid) : String :=
  match m.ty with
  | some ty =>
    let q := "::".intercalate (ty.splitOn "::").dropLast
    if q.isEmpty then ns else q
  | none => ns

/-- The action `child`, declared as `d`, is a member of `parent`. -/
def isMemberOf (child : ActionKey) (d : ActionDef) (parent : ActionKey) : Bool :=
  (d.memberOf.getD []).any fun m => parentNamespace child.1 m == parent.1 && m.id == parent.2

/-- One expansion: the actions of `S`, and each declared action outside `S` that is a member of
one in `S`. -/
def expandOnce (f : Fragment) (S : List ActionKey) : List ActionKey :=
  S ++ ((actionDefs f).filter fun (c, d) => !S.contains c && S.any (isMemberOf c d ·)).map (·.1)

/-- `n` expansions. -/
def expandN (f : Fragment) : Nat → List ActionKey → List ActionKey
  | 0, S => S
  | n + 1, S => expandN f n (expandOnce f S)

/-- The actions `starts`, and every action that is, transitively, a member of one of them. -/
def closure (f : Fragment) (starts : List ActionKey) : List ActionKey :=
  expandN f ((actionDefs f).length + 1) starts

/-- The order the crate sorts actions in: by namespace, then id. -/
def actionLe (a b : ActionKey) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))

/-- The actions an action scope reaches (crate `scope_target_actions`), sorted and free of
duplicates. -/
def scopeTargetActions (a : ScopedAction) (f : Fragment) : List ActionKey :=
  let out := match a with
    | .concrete ns id => [(ns, id)]
    | .list l => closure f l
    | .unconstrained => (actionDefs f).map (fun (x : ActionKey × ActionDef) => x.1)
  ((out.filter fun x => !isDeclared f x || isAppliable f x).mergeSort actionLe).eraseDups

/-! ## With hash indices

`scopeTargetActions` looks each action up in its namespace's list (`isDeclared`, `isAppliable`)
and removes duplicates by comparing each action with the ones kept (`List.eraseDups`); `closure`
expands the set once per declared action, testing each member's parents against the list of the
set. With `n` actions, an unconstrained scope took time quadratic in `n` and a listed one cubic.
`scopeTargetActionsImpl` looks actions up in a hash index of the fragment (when there are more
than a few), sorts them and removes duplicates with a hash set, in time `O(n log n)`.
`closureImpl` computes the same expansions, but each reads only the declarations that name a
parent the expansion before added (`expandOnce_eq_round`: the other declarations that name a
parent in the set are in it already), found in an index from each action to the positions of its
members' declarations (`childIx`), and it stops at the fixpoint. Each declaration is then read
once per parent it names, so the closure takes time `O(n + m log m)` in the number `n` of actions
and `m` of `memberOf` entries, however deep the group hierarchy, like the crate's worklist.
`scopeTargetActions_eq_impl` and `closure_eq_impl` prove them equal to the definitions above, and
their `csimp` attributes make the compiled code run them. -/

/-- The fragment's actions, by namespace and id: the first namespace of each key and the first
declaration of each id in it, as `findAction?` finds them. -/
def actionIx (f : Fragment) : Std.HashMap (Option String) (Std.HashMap String ActionDef) :=
  Index.lookupIndex (f.map fun p => (p.1, Index.lookupIndex p.2.actions))

/-- `findAction?`, in the index. -/
def findActionIx (ix : Std.HashMap (Option String) (Std.HashMap String ActionDef))
    (a : ActionKey) : Option ActionDef :=
  ix[nsKey a.1]?.bind fun m => m[a.2]?

theorem findActionIx_eq (f : Fragment) (a : ActionKey) :
    findActionIx (actionIx f) a = findAction? f a := by
  simp only [findActionIx, actionIx, findAction?, Index.lookupIndex_getElem?]
  rw [Index.lookup_map_snd (fun (ns : NamespaceDef) =>
    (Index.lookupIndex ns.actions : Std.HashMap String ActionDef))]
  cases f.lookup (nsKey a.1) with
  | none => rfl
  | some ns => simp [Index.lookupIndex_getElem?]

/-- `isDeclared`, in the index. -/
def isDeclaredIx (ix : Std.HashMap (Option String) (Std.HashMap String ActionDef))
    (a : ActionKey) : Bool :=
  (findActionIx ix a).isSome

/-- The declaration, if any, lets an action receive a request: `isAppliable` of the declaration
`findAction?` finds. -/
def appliable : Option ActionDef → Bool
  | some d => match d.appliesTo with
    | some s => !s.principalTypes.isEmpty && !s.resourceTypes.isEmpty
    | none => false
  | none => false

theorem isAppliable_eq_appliable (f : Fragment) (a : ActionKey) :
    isAppliable f a = appliable (findAction? f a) := by
  unfold isAppliable appliable
  cases findAction? f a <;> rfl

/-- `isAppliable`, in the index. -/
def isAppliableIx (ix : Std.HashMap (Option String) (Std.HashMap String ActionDef))
    (a : ActionKey) : Bool :=
  appliable (findActionIx ix a)

theorem isDeclaredIx_eq (f : Fragment) (a : ActionKey) :
    isDeclaredIx (actionIx f) a = isDeclared f a := by
  simp only [isDeclaredIx, isDeclared, findActionIx_eq]

theorem isAppliableIx_eq (f : Fragment) (a : ActionKey) :
    isAppliableIx (actionIx f) a = isAppliable f a := by
  simp only [isAppliableIx, isAppliable_eq_appliable, findActionIx_eq]

/-- The parents a declaration's `memberOf` entries name. -/
def parentsOf (e : ActionKey × ActionDef) : List ActionKey :=
  (e.2.memberOf.getD []).map fun m => (parentNamespace e.1.1 m, m.id)

theorem any_isMemberOf_iff (S : List ActionKey) (e : ActionKey × ActionDef) :
    S.any (isMemberOf e.1 e.2 ·) = true ↔ ∃ p ∈ parentsOf e, p ∈ S := by
  simp only [isMemberOf, parentsOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_map]
  constructor
  · rintro ⟨p, hp, m, hm, h1, h2⟩
    exact ⟨p, ⟨m, hm, by rw [h1, h2]⟩, hp⟩
  · rintro ⟨p, ⟨m, hm, rfl⟩, hp⟩
    exact ⟨_, hp, m, hm, rfl, rfl⟩

/-- For each action, the positions in `defs` of the declarations that name it as a parent, in
decreasing order (the fold prepends them; `childPositions` sorts them). -/
def childIx (defs : List (ActionKey × ActionDef)) : Std.HashMap ActionKey (List Nat) :=
  defs.zipIdx.foldl
    (fun h x => (parentsOf x.1).foldl (fun h p => h.insert p (x.2 :: h.getD p [])) h) ∅

theorem mem_childIx_step (i j : Nat) (p : ActionKey) :
    ∀ (ps : List ActionKey) (h : Std.HashMap ActionKey (List Nat)),
      i ∈ (ps.foldl (fun h p => h.insert p (j :: h.getD p [])) h).getD p [] ↔
        i ∈ h.getD p [] ∨ (i = j ∧ p ∈ ps)
  | [], h => by simp
  | q :: ps, h => by
    rw [List.foldl_cons, mem_childIx_step i j p ps, Std.HashMap.getD_insert]
    by_cases hq : q = p
    · subst hq
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, true_or, and_true]
      constructor
      · rintro ((h | h) | ⟨h, -⟩)
        · exact Or.inr h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
    · have h1 : (q == p) = false := beq_eq_false_iff_ne.mpr hq
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Ne.symm hq, false_or]

theorem mem_childIx_go (p : ActionKey) (i : Nat) :
    ∀ (l : List ((ActionKey × ActionDef) × Nat)) (h : Std.HashMap ActionKey (List Nat)),
      i ∈ (l.foldl (fun h x =>
          (parentsOf x.1).foldl (fun h p => h.insert p (x.2 :: h.getD p [])) h) h).getD p [] ↔
        i ∈ h.getD p [] ∨ ∃ e, (e, i) ∈ l ∧ p ∈ parentsOf e
  | [], h => by simp
  | x :: l, h => by
    rw [List.foldl_cons, mem_childIx_go p i l, mem_childIx_step]
    constructor
    · rintro ((h1 | ⟨rfl, h2⟩) | ⟨e, he, hp⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨x.1, by simp, h2⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hp⟩
    · rintro (h1 | ⟨e, he, hp⟩)
      · exact Or.inl (Or.inl h1)
      · rcases List.mem_cons.mp he with he | he
        · subst he; exact Or.inl (Or.inr ⟨rfl, hp⟩)
        · exact Or.inr ⟨e, he, hp⟩

theorem mem_childIx (defs : List (ActionKey × ActionDef)) (p : ActionKey) (i : Nat) :
    i ∈ (childIx defs).getD p [] ↔ ∃ e, defs[i]? = some e ∧ p ∈ parentsOf e := by
  rw [childIx, mem_childIx_go]
  simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or, List.mem_zipIdx_iff_getElem?]

/-- The positions of the declarations that name a parent in `F`, in increasing order. -/
def childPositions (kids : Std.HashMap ActionKey (List Nat)) (F : List ActionKey) : List Nat :=
  Index.dedupSorted ((F.flatMap fun p => kids.getD p []).mergeSort fun a b => decide (a ≤ b))

theorem childPositions_pairwise (kids : Std.HashMap ActionKey (List Nat)) (F : List ActionKey) :
    (childPositions kids F).Pairwise (· < ·) := by
  apply Index.pairwise_dedupSorted
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (F.flatMap fun p => kids.getD p [])
  simpa only [decide_eq_true_eq] using this

theorem mem_childPositions (kids : Std.HashMap ActionKey (List Nat)) (F : List ActionKey)
    (i : Nat) : i ∈ childPositions kids F ↔ ∃ p ∈ F, i ∈ kids.getD p [] := by
  simp only [childPositions, Index.mem_dedupSorted, List.mem_mergeSort, List.mem_flatMap]

/-- One expansion, from the actions `F` added by the one before: the declared actions not in
`set` whose declarations, at the positions `childIx` gives, name a parent in `F`. -/
def roundNew (defs : Array (ActionKey × ActionDef)) (kids : Std.HashMap ActionKey (List Nat))
    (set : Std.HashSet ActionKey) (F : List ActionKey) : List ActionKey :=
  (childPositions kids F).filterMap fun i =>
    match defs[i]? with
    | some e => if set.contains e.1 then none else some e.1
    | none => none

/-- Every declaration in `L` that names a parent in `S` but not in `F` is in `S`: an expansion
of `S` adds only members of the actions `F`. -/
def Settled (L : List (ActionKey × ActionDef)) (S F : List ActionKey) : Prop :=
  ∀ e ∈ L, ∀ p ∈ parentsOf e, p ∈ S → p ∉ F → e.1 ∈ S

theorem filter_map_fst_eq (set : Std.HashSet ActionKey) (S : List ActionKey)
    (hset : ∀ x, set.contains x = S.contains x) (g : Nat → Option (ActionKey × ActionDef)) :
    ∀ Q : List Nat, ((Q.filterMap g).filter fun e => !S.contains e.1).map (·.1) =
      Q.filterMap fun i => match g i with
        | some e => if set.contains e.1 then none else some e.1
        | none => none
  | [] => rfl
  | i :: Q => by
    rw [List.filterMap_cons, List.filterMap_cons]
    cases g i with
    | none => exact filter_map_fst_eq set S hset g Q
    | some e =>
      have ih := filter_map_fst_eq set S hset g Q
      simp only [hset e.1]
      cases hc : S.contains e.1 with
      | true =>
        simp only [List.filter_cons, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih
      | false =>
        simp only [List.filter_cons, hc, Bool.not_false, ↓reduceIte, List.map_cons,
          Bool.false_eq_true]
        exact congrArg _ ih

/-- **An expansion reads only the children of the actions added last.** -/
theorem expandOnce_eq_round (f : Fragment) (S F : List ActionKey) (set : Std.HashSet ActionKey)
    (hset : ∀ x, set.contains x = S.contains x) (hF : ∀ x ∈ F, x ∈ S)
    (hI : Settled (actionDefs f) S F) :
    expandOnce f S = S ++ roundNew (actionDefs f).toArray (childIx (actionDefs f)) set F := by
  let L := actionDefs f
  let qF : ActionKey × ActionDef → Bool := fun e => (parentsOf e).any (F.contains ·)
  have hqF : ∀ e, qF e = true ↔ ∃ p ∈ parentsOf e, p ∈ F := by
    intro e; simp only [qF, List.any_eq_true, List.contains_iff_mem]
  have hcongr : (L.filter fun (c, d) => !S.contains c && S.any (isMemberOf c d ·)) =
      (L.filter qF).filter fun e => !S.contains e.1 := by
    rw [List.filter_filter]
    apply List.filter_congr
    rintro ⟨c, d⟩ he
    simp only []
    cases hc : S.contains c with
    | true => rfl
    | false =>
      simp only [Bool.not_false, Bool.true_and]
      rw [Bool.eq_iff_iff, any_isMemberOf_iff S (c, d), hqF]
      constructor
      · rintro ⟨p, hp, hpS⟩
        by_cases hpF : p ∈ F
        · exact ⟨p, hp, hpF⟩
        · exact absurd (List.contains_iff_mem.mpr (hI (c, d) he p hp hpS hpF)) (by rw [hc]; decide)
      · rintro ⟨p, hp, hpF⟩; exact ⟨p, hp, hF p hpF⟩
  have hpos := Index.filter_eq_filterMap_getElem? qF L 0 (childPositions (childIx L) F)
    (childPositions_pairwise _ _) (by
      intro i
      rw [mem_childPositions]
      simp only [Nat.zero_le, true_and, Nat.sub_zero]
      constructor
      · rintro ⟨p, hpF, hi⟩
        obtain ⟨e, he, hp⟩ := (mem_childIx L p i).mp hi
        exact ⟨e, he, (hqF e).mpr ⟨p, hp, hpF⟩⟩
      · rintro ⟨e, he, hq⟩
        obtain ⟨p, hp, hpF⟩ := (hqF e).mp hq
        exact ⟨p, hpF, (mem_childIx L p i).mpr ⟨e, he, hp⟩⟩)
  simp only [Nat.sub_zero] at hpos
  rw [expandOnce]
  show S ++ (L.filter fun (c, d) => !S.contains c && S.any (isMemberOf c d ·)).map (·.1) = _
  rw [hcongr, hpos, filter_map_fst_eq set S hset]
  simp only [roundNew, List.getElem?_toArray]
  rfl

/-- `expandN`, from the actions `acc` (also in `set`), of which `F` were added by the last
expansion, expanding only until the set stops growing. -/
def closureLoop (defs : Array (ActionKey × ActionDef)) (kids : Std.HashMap ActionKey (List Nat)) :
    Nat → Array ActionKey → Std.HashSet ActionKey → List ActionKey → List ActionKey
  | 0, acc, _, _ => acc.toList
  | n + 1, acc, set, F =>
    let new := roundNew defs kids set F
    if new.isEmpty then acc.toList
    else closureLoop defs kids n (acc ++ new) (set.insertMany new) new

theorem expandN_of_fixed (f : Fragment) (S : List ActionKey) (h : expandOnce f S = S) :
    ∀ n, expandN f n S = S
  | 0 => rfl
  | n + 1 => by rw [expandN, h, expandN_of_fixed f S h n]

theorem closureLoop_eq (f : Fragment) :
    ∀ (n : Nat) (acc : Array ActionKey) (set : Std.HashSet ActionKey) (F : List ActionKey),
      (∀ x, set.contains x = acc.toList.contains x) → (∀ x ∈ F, x ∈ acc.toList) →
      Settled (actionDefs f) acc.toList F →
      closureLoop (actionDefs f).toArray (childIx (actionDefs f)) n acc set F =
        expandN f n acc.toList
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, acc, set, F, hset, hF, hI => by
    have hstep := expandOnce_eq_round f acc.toList F set hset hF hI
    rw [closureLoop, expandN, hstep]
    by_cases h : (roundNew (actionDefs f).toArray (childIx (actionDefs f)) set F).isEmpty
    · rw [List.isEmpty_iff.mp h, List.append_nil] at hstep ⊢
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact (expandN_of_fixed f _ hstep n).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [closureLoop_eq f n _ _ _ (by
          intro x
          rw [Std.HashSet.contains_insertMany_list, hset, Array.toList_appendList,
            List.contains_append])
        (by
          intro x hx
          rw [Array.toList_appendList]
          exact List.mem_append_right _ hx)
        (by
          intro e he p hp hpS hpF
          rw [Array.toList_appendList] at hpS ⊢
          rcases List.mem_append.mp hpS with hpS | hpS
          · by_cases hpF' : p ∈ F
            · by_cases heS : e.1 ∈ acc.toList
              · exact List.mem_append_left _ heS
              · apply List.mem_append_right
                have hmem : e.1 ∈ expandOnce f acc.toList := by
                  rw [expandOnce]
                  apply List.mem_append_right
                  apply List.mem_map.mpr
                  refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
                  obtain ⟨c, d⟩ := e
                  simp only [Bool.and_eq_true, Bool.not_eq_true']
                  refine ⟨?_, (any_isMemberOf_iff _ (c, d)).mpr ⟨p, hp, hpS⟩⟩
                  simpa using heS
                rw [hstep] at hmem
                rcases List.mem_append.mp hmem with h' | h'
                · exact absurd h' heS
                · exact h'
            · exact List.mem_append_left _ (hI e he p hp hpS hpF')
          · exact absurd hpS hpF)]
      rw [Array.toList_appendList]

/-- `closure`, expanding only until the set stops growing, each expansion reading only the
children of the actions the one before added (the first, of the distinct `starts`). -/
def closureImpl (f : Fragment) (starts : List ActionKey) : List ActionKey :=
  let defs := actionDefs f
  closureLoop defs.toArray (childIx defs) (defs.length + 1) starts.toArray
    (Std.HashSet.ofList starts) (Index.eraseDupsImpl starts)

@[csimp]
theorem closure_eq_impl : @closure = @closureImpl := by
  funext f starts
  simp only [closure, closureImpl]
  rw [closureLoop_eq f _ starts.toArray _ (Index.eraseDupsImpl starts)
    (by intro x; rw [Std.HashSet.contains_ofList, List.toList_toArray])
    (by
      intro x hx
      rw [List.toList_toArray]
      exact List.mem_eraseDups.mp (Index.eraseDupsImpl_eq starts ▸ hx))
    (by
      intro e _ p _ hpS hpF
      rw [List.toList_toArray] at hpS
      exact absurd (Index.eraseDupsImpl_eq starts ▸ List.mem_eraseDups.mpr hpS) hpF),
    List.toList_toArray]

/-- `scopeTargetActions`, with the duplicates removed with a hash set and, when the scope reaches
more than `Index.fewLookups` actions, the actions looked up in an index of the fragment. -/
def scopeTargetActionsImpl (a : ScopedAction) (f : Fragment) : List ActionKey :=
  let out := match a with
    | .concrete ns id => [(ns, id)]
    | .list l => closure f l
    | .unconstrained => (actionDefs f).map (fun (x : ActionKey × ActionDef) => x.1)
  let kept :=
    if out.length ≤ Index.fewLookups then out.filter fun x => !isDeclared f x || isAppliable f x
    else
      let ix := actionIx f
      out.filter fun x => !isDeclaredIx ix x || isAppliableIx ix x
  Index.eraseDupsImpl (kept.mergeSort actionLe)

@[csimp]
theorem scopeTargetActions_eq_impl : @scopeTargetActions = @scopeTargetActionsImpl := by
  funext a f
  simp only [scopeTargetActions, scopeTargetActionsImpl, Index.eraseDupsImpl_eq, isDeclaredIx_eq,
    isAppliableIx_eq, ite_self]

end Dogwood.Frontend.Cedarify
