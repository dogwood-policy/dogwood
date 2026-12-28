import Dogwood.Frontend.Augment.Util
import Dogwood.Frontend.Index

/-!
# Replacing many actions of a fragment at once

`setAction` rebuilds the namespace's action list to replace one action, so a fold that replaces
each of `n` actions of a namespace in turn takes time quadratic in `n`. When the actions of each
namespace are in strictly increasing order, which `insertKey` assumes, `setAction` replaces the
action in place (`insertKey_replace`), and the fold is the fragment with all its updates applied
at once (`withUpdates`): `foldlM_batch` proves this for a fold whose step replaces at most one
action, and whose steps touch distinct actions. `withUpdatesIx` applies the updates in one pass,
with them in a hash map, against an index of the fragment (`nsIx`).
-/

namespace Dogwood.Frontend.Augment

open CedarSchema

/-- Whether the keys of a list are in strictly increasing order. -/
def ascending {α : Type} : List (String × α) → Bool
  | a :: b :: rest => decide (a.1 < b.1) && ascending (b :: rest)
  | _ => true

theorem ascending_cons {α : Type} {p : String × α} {rest : List (String × α)}
    (h : ascending (p :: rest) = true) : ascending rest = true ∧ ∀ q ∈ rest, p.1 < q.1 := by
  induction rest generalizing p with
  | nil => exact ⟨rfl, by simp⟩
  | cons b rest ih =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpb, hb⟩ := h
    refine ⟨hb, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hpb
    · exact Std.lt_trans hpb ((ih hb).2 q hq)

theorem ascending_map_snd {α β : Type} (g : String → α → β) :
    ∀ l : List (String × α), ascending (l.map fun q => (q.1, g q.1 q.2)) = ascending l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := ascending_map_snd g (b :: rest)
    simp only [List.map_cons] at ih
    simp only [List.map_cons, ascending, ih]

/-- In a list of strictly increasing keys that has `id`, `insertKey id v` replaces it. -/
theorem insertKey_replace {α : Type} (id : String) (v : α) :
    ∀ l : List (String × α), ascending l = true → (l.lookup id).isSome →
      insertKey id v l = l.map fun q => if q.1 == id then (q.1, v) else q
  | [], _, h => by simp at h
  | (k', v') :: rest, ha, hl => by
    obtain ⟨hr, hlt⟩ := ascending_cons ha
    by_cases hk : id = k'
    · subst hk
      have hrest : (rest.map fun q => if q.1 == id then (q.1, v) else q) = rest := by
        apply Index.map_eq_self_of_mem
        intro q hq
        have : (q.1 == id) = false :=
          beq_eq_false_iff_ne.mpr fun h => Std.lt_irrefl (a := id) (h ▸ hlt q hq)
        simp only [this, Bool.false_eq_true, ↓reduceIte]
      simp only [insertKey, Std.lt_irrefl, ↓reduceIte, beq_self_eq_true, List.map_cons, hrest]
    · have h1 : (id == k') = false := beq_eq_false_iff_ne.mpr hk
      have h2 : (k' == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
      have hin : (rest.lookup id).isSome := by simp only [List.lookup, h1] at hl; exact hl
      obtain ⟨q, hq, hqid⟩ := Index.mem_of_lookup_isSome hin
      have hnlt : ¬ id < k' := fun h => Std.Asymm.asymm _ _ h (hqid ▸ hlt q hq)
      simp only [insertKey, hnlt, h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        insertKey_replace id v rest hr hin]

/-- The actions of the namespace `k` with the updates `U` applied: each action whose
`(namespace, id)` has an update replaced by it. -/
def updActs (U : List ((Option String × String) × ActionDef)) (k : Option String)
    (acts : List (String × ActionDef)) : List (String × ActionDef) :=
  acts.map fun q => (q.1, (U.lookup (k, q.1)).getD q.2)

/-- The fragment `f₀` with the updates `U`: each namespace with an update replaced, as
`setNs` replaces it, by its first declaration with the updated actions. -/
def withUpdates (f₀ : Fragment) (U : List ((Option String × String) × ActionDef)) : Fragment :=
  f₀.map fun p => (p.1,
    if (U.map (·.1.1)).contains p.1 then
      match getNs f₀ p.1 with
      | some nd => { nd with actions := updActs U p.1 nd.actions }
      | none => p.2
    else p.2)

theorem lookup_none_of_not_touched (U : List ((Option String × String) × ActionDef))
    (k : Option String) (i : String) (h : (U.map (·.1.1)).contains k = false) :
    U.lookup (k, i) = none := by
  rw [Index.lookup_eq_find?]
  cases hf : U.find? (·.1 == (k, i)) with
  | none => rfl
  | some u =>
    have hu := List.mem_of_find?_eq_some hf
    have he : u.1 = (k, i) := by simpa using List.find?_some hf
    have : (U.map (·.1.1)).contains k = true := by
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨u, hu, by rw [he]⟩
    simp_all

theorem getNs_withUpdates (f₀ : Fragment) (U : List ((Option String × String) × ActionDef))
    (k : Option String) :
    getNs (withUpdates f₀ U) k =
      (getNs f₀ k).map fun nd => { nd with actions := updActs U k nd.actions } := by
  simp only [getNs, withUpdates]
  rw [Index.lookup_map_key (fun k' (nd' : NamespaceDef) =>
    if (U.map (·.1.1)).contains k' then
      match f₀.lookup k' with
      | some nd => { nd with actions := updActs U k' nd.actions }
      | none => nd'
    else nd')]
  cases hl : f₀.lookup k with
  | none => rfl
  | some nd =>
    simp only [Option.map_some]
    by_cases ht : (U.map (·.1.1)).contains k = true
    · simp only [ht, ↓reduceIte]
    · have : updActs U k nd.actions = nd.actions := by
        apply Index.map_eq_self_of_mem
        intro q _
        simp [lookup_none_of_not_touched U k q.1 (by simpa using ht)]
      simp only [ht, Bool.false_eq_true, ↓reduceIte, this]

theorem lookup_updActs (U : List ((Option String × String) × ActionDef)) (k : Option String)
    (id : String) :
    ∀ acts : List (String × ActionDef),
      (updActs U k acts).lookup id = (acts.lookup id).map fun a => (U.lookup (k, id)).getD a
  | [] => rfl
  | (i, a) :: rest => by
    simp only [updActs, List.map_cons, List.lookup]
    by_cases h : id = i
    · subst h; simp
    · have h1 : (id == i) = false := beq_eq_false_iff_ne.mpr h
      simp only [h1]
      exact lookup_updActs U k id rest

/-- The step: replacing an action of the fragment with the updates `U` is adding its update. -/
theorem setAction_withUpdates (f₀ : Fragment) (U : List ((Option String × String) × ActionDef))
    (k : Option String) (id : String) (a' : ActionDef) (nd : NamespaceDef)
    (hk : getNs f₀ k = some nd) (hid : (nd.actions.lookup id).isSome)
    (hasc : ascending nd.actions = true) (hU : U.lookup (k, id) = none) :
    setAction (withUpdates f₀ U) k id a' = withUpdates f₀ (U ++ [((k, id), a')]) := by
  have hacts :
      insertKey id a' (updActs U k nd.actions) = updActs (U ++ [((k, id), a')]) k nd.actions := by
    have hasc' : ascending (updActs U k nd.actions) = true := by
      rw [updActs, ascending_map_snd (fun i a => (U.lookup (k, i)).getD a)]; exact hasc
    rw [insertKey_replace id a' _ hasc'
      (by rw [lookup_updActs]; simpa using hid)]
    simp only [updActs, List.map_map]
    apply List.map_congr_left
    intro q _
    simp only [Function.comp, Index.lookup_append_single]
    by_cases hq : q.1 = id
    · simp [hq, hU]
    · have h1 : (q.1 == id) = false := beq_eq_false_iff_ne.mpr hq
      have h2 : ((k, q.1) == (k, id)) = false :=
        beq_eq_false_iff_ne.mpr fun h => hq (Prod.mk.inj h).2
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.or_none]
  simp only [setAction, getNs_withUpdates, hk, Option.map_some]
  rw [hacts]
  simp only [setNs, withUpdates, List.map_map]
  apply List.map_congr_left
  rintro ⟨pk, pn⟩ _
  simp only [Function.comp]
  by_cases hp : pk = k
  · subst hp
    have hc : ((U ++ [((pk, id), a')]).map (·.1.1)).contains pk = true := by simp
    simp only [beq_self_eq_true, ↓reduceIte, hc, hk]
  · have h1 : (pk == k) = false := beq_eq_false_iff_ne.mpr hp
    have hc : ((U ++ [((k, id), a')]).map (·.1.1)).contains pk = (U.map (·.1.1)).contains pk := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.contains_append,
        List.contains_cons, List.contains_nil, h1, Bool.or_false]
    have hupd : ∀ acts, updActs (U ++ [((k, id), a')]) pk acts = updActs U pk acts := by
      intro acts
      apply List.map_congr_left
      intro q _
      have : ((pk, q.1) == (k, id)) = false :=
        beq_eq_false_iff_ne.mpr fun h => hp (Prod.mk.inj h).1
      simp only [Index.lookup_append_single, this, Bool.false_eq_true, ↓reduceIte, Option.or_none]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hc, hupd]

/-- An index of a fragment: each namespace's first declaration and an index of its actions. -/
abbrev NsIx := Std.HashMap (Option String) (NamespaceDef × Std.HashMap String ActionDef)

/-- The index of the fragment (`getNs`, `List.lookup`). -/
def nsIx (f : Fragment) : NsIx :=
  Index.lookupIndex (f.map fun p => (p.1, (p.2, Index.lookupIndex p.2.actions)))

theorem nsIx_getElem? (f : Fragment) (k : Option String) :
    (nsIx f)[k]? = (getNs f k).map fun nd => (nd, Index.lookupIndex nd.actions) := by
  rw [nsIx, Index.lookupIndex_getElem?, Index.lookup_map_snd (fun (nd : NamespaceDef) =>
    ((nd, Index.lookupIndex nd.actions) : NamespaceDef × Std.HashMap String ActionDef))]
  rfl

/-- `withUpdates`, with the updates in a hash map and the updated namespaces in a hash set. -/
def withUpdatesIx (f₀ : Fragment) (ix : NsIx)
    (U : List ((Option String × String) × ActionDef)) : Fragment :=
  let upd := Index.lookupIndex U
  let touched := Std.HashSet.ofList (U.map (·.1.1))
  f₀.map fun p => (p.1,
    if touched.contains p.1 then
      match ix[p.1]? with
      | some (nd, _) =>
        { nd with actions := nd.actions.map fun q => (q.1, (upd[(p.1, q.1)]?).getD q.2) }
      | none => p.2
    else p.2)

theorem withUpdatesIx_eq (f₀ : Fragment) (U : List ((Option String × String) × ActionDef)) :
    withUpdatesIx f₀ (nsIx f₀) U = withUpdates f₀ U := by
  simp only [withUpdatesIx, withUpdates, Std.HashSet.contains_ofList, nsIx_getElem?,
    Index.lookupIndex_getElem?, updActs]
  apply List.map_congr_left
  intro p _
  cases getNs f₀ p.1 <;> rfl

theorem withUpdates_nil (f₀ : Fragment) : withUpdates f₀ [] = f₀ := by
  simp only [withUpdates, List.map_nil, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  exact List.map_id'' (fun _ => rfl) f₀

/-- An update of one action: its namespace key and id, and its new declaration. -/
abbrev Update := (Option String × String) × ActionDef

/-- The fragment with the update, if any, applied by `setAction`. -/
def applyUpdate (f : Fragment) : Option Update → Fragment
  | none => f
  | some ((k, id), a) => setAction f k id a

theorem actionAt_withUpdates (f₀ : Fragment) (U : List Update) (k : Option String) (id : String)
    (hU : U.lookup (k, id) = none) : actionAt (withUpdates f₀ U) k id = actionAt f₀ k id := by
  simp only [actionAt, getNs_withUpdates]
  cases getNs f₀ k with
  | none => rfl
  | some nd => simp only [Option.map_some, Option.bind_some, lookup_updActs, hU, Option.getD_none,
      Option.map_id']

/-- **A fold whose steps each replace at most one action is applying their updates at once**,
when the steps touch distinct actions (`keys`) of namespaces whose actions are in strictly
increasing order, and a step reads the fragment only at the actions it may touch (`hframe`). -/
theorem foldlM_batch {τ : Type} (f₀ : Fragment)
    (target : Fragment → τ → Except String (Option Update))
    (keys : τ → Option String × String → Prop)
    (hS : ∀ k nd, getNs f₀ k = some nd → ascending nd.actions = true)
    (hframe : ∀ U t, (∀ c, keys t c → U.lookup c = none) →
      target (withUpdates f₀ U) t = target f₀ t)
    (hvalid : ∀ t c a', target f₀ t = .ok (some (c, a')) →
      keys t c ∧ ∃ nd, getNs f₀ c.1 = some nd ∧ (nd.actions.lookup c.2).isSome) :
    ∀ (ts : List τ) (U : List Update), ts.Pairwise (fun t t' => ∀ c, keys t c → ¬ keys t' c) →
      (∀ t ∈ ts, ∀ c, keys t c → U.lookup c = none) →
      ts.foldlM (fun f t => (target f t).map (applyUpdate f)) (withUpdates f₀ U) =
        (ts.mapM (target f₀)).map fun ups => withUpdates f₀ (U ++ ups.filterMap id)
  | [], U, _, _ => by simp [Except.map, pure, Except.pure]
  | t :: rest, U, hP, hD => by
    rw [List.foldlM_cons, List.mapM_cons, hframe U t (hD t (List.mem_cons_self ..))]
    have hP' := (List.pairwise_cons.mp hP).2
    cases ht : target f₀ t with
    | error e => rfl
    | ok o =>
      cases o with
      | none =>
        have hrest := foldlM_batch f₀ target keys hS hframe hvalid rest U hP'
          (fun t' ht' => hD t' (List.mem_cons_of_mem _ ht'))
        simp only [Except.map, bind, Except.bind, applyUpdate] at hrest ⊢
        rw [hrest]
        cases rest.mapM (target f₀) with
        | error e => rfl
        | ok ups => simp [pure, Except.pure]
      | some u =>
        obtain ⟨⟨k, id⟩, a'⟩ := u
        obtain ⟨hk, nd, hnd, hid⟩ := hvalid t (k, id) a' ht
        have hstep := setAction_withUpdates f₀ U k id a' nd hnd hid (hS k nd hnd)
          (hD t (List.mem_cons_self ..) (k, id) hk)
        have hrest := foldlM_batch f₀ target keys hS hframe hvalid rest (U ++ [((k, id), a')]) hP'
          (by
            intro t' ht' c hc
            rw [Index.lookup_append_single, hD t' (List.mem_cons_of_mem _ ht') c hc]
            have hne : c ≠ (k, id) := fun h =>
              (List.pairwise_cons.mp hP).1 t' ht' (k, id) hk (h ▸ hc)
            simp [beq_eq_false_iff_ne.mpr hne])
        simp only [Except.map, bind, Except.bind, applyUpdate] at hrest ⊢
        rw [hstep, hrest]
        cases rest.mapM (target f₀) with
        | error e => rfl
        | ok ups => simp [pure, Except.pure, List.append_assoc]

/-- `foldlM_batch` from the fragment itself. -/
theorem foldlM_batch_nil {τ : Type} (f₀ : Fragment)
    (target : Fragment → τ → Except String (Option Update))
    (keys : τ → Option String × String → Prop)
    (hS : ∀ k nd, getNs f₀ k = some nd → ascending nd.actions = true)
    (hframe : ∀ U t, (∀ c, keys t c → U.lookup c = none) →
      target (withUpdates f₀ U) t = target f₀ t)
    (hvalid : ∀ t c a', target f₀ t = .ok (some (c, a')) →
      keys t c ∧ ∃ nd, getNs f₀ c.1 = some nd ∧ (nd.actions.lookup c.2).isSome)
    (ts : List τ) (hP : ts.Pairwise (fun t t' => ∀ c, keys t c → ¬ keys t' c)) :
    ts.foldlM (fun f t => (target f t).map (applyUpdate f)) f₀ =
      (ts.mapM (target f₀)).map fun ups => withUpdates f₀ (ups.filterMap id) := by
  have h := foldlM_batch f₀ target keys hS hframe hvalid ts [] hP (by intros; rfl)
  rw [withUpdates_nil] at h
  simpa using h

/-- Every namespace's actions are in strictly increasing order. -/
def allAscending (f : Fragment) : Bool := f.all fun p => ascending p.2.actions

theorem ascending_of_allAscending {f : Fragment} (h : allAscending f = true) :
    ∀ k nd, getNs f k = some nd → ascending nd.actions = true := by
  intro k nd hk
  rw [getNs, Index.lookup_eq_find?] at hk
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hk
  exact (List.all_eq_true.mp h) p (List.mem_of_find?_eq_some hp)

/-- The action a target `(namespace, id)` names, as `nsKey` keys its namespace. -/
def nsKeys (t : String × String) (c : Option String × String) : Prop :=
  nsKey t.1 = .ok c.1 ∧ c.2 = t.2

theorem pairwise_nsKeys {ts : List (String × String)} (h : ts.Nodup) :
    ts.Pairwise fun t t' => ∀ c, nsKeys t c → ¬ nsKeys t' c := by
  apply h.imp
  intro t t' hne c ⟨h1, h2⟩ ⟨h1', h2'⟩
  exact hne (Prod.ext (nsKey_inj h1 h1') (h2.symm.trans h2'))

end Dogwood.Frontend.Augment
