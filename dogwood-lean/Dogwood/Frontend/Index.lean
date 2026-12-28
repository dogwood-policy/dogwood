import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import Cedar.Data.Map
import Cedar.Spec.Value

/-!
# Hash indices of declaration lists

The frontend looks names up in the lists a schema fragment declares them in. The compiled code
looks them up in hash maps and hash sets built from those lists instead (`Derive.Decls`,
`Resolve.Defs`, `Augment.DefsIx`, `Augment.TypeDefs`, `Augment.nsIx`, `Augment.provIx`,
`Cedarify.actionIx`, `Validate.actionsIndex`); `foldl_insertIfNew_getElem?` and
`lookupIndex_getElem?` prove a lookup in an index the lookup in its list. `nodupImpl` and
`eraseDupsImpl` decide `List.Nodup` and compute `List.eraseDups` with a hash set, and
`dedupSortedImpl` removes the duplicates of a sorted list in one tail-recursive pass;
`filter_eq_filterMap_getElem?` computes a filter from the positions of the elements it keeps.
The rest are lemmas about `List.lookup` that the proofs of those implementations share.
-/

namespace Dogwood.Frontend.Index

/-- Folding `insertIfNew` over a list keeps the first value of each key: looking a key up in the
result finds the first element of the list with that key, unless the map had it already. -/
theorem foldl_insertIfNew_getElem? {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (key : γ → α) (val : γ → β) (a : α) :
    ∀ (l : List γ) (m : Std.HashMap α β),
      (l.foldl (fun m p => m.insertIfNew (key p) (val p)) m)[a]? =
        m[a]?.or ((l.find? (key · == a)).map val)
  | [], m => by simp
  | p :: rest, m => by
    rw [List.foldl_cons, foldl_insertIfNew_getElem? key val a rest, List.find?_cons,
      Std.HashMap.getElem?_insertIfNew]
    by_cases hk : key p = a
    · subst hk
      by_cases hm : key p ∈ m
      · simp [hm]
      · simp [hm]
    · have : (key p == a) = false := by simpa using hk
      simp [this]

/-- The first value of each key of a list, by folding from the empty map. -/
theorem foldl_insertIfNew_empty_getElem? {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (key : γ → α) (val : γ → β) (l : List γ) (a : α) :
    (l.foldl (fun (m : Std.HashMap α β) p => m.insertIfNew (key p) (val p)) ∅)[a]? =
      (l.find? (key · == a)).map val := by
  rw [foldl_insertIfNew_getElem?]
  simp

/-- Looking a key up in a hash map of a Cedar `Map`'s bindings, built with `insertIfNew`, is
looking it up in the `Map`. -/
theorem map_find?_eq_foldl {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Cedar.Data.Map α β) (k : α) :
    (m.toList.foldl (fun (h : Std.HashMap α β) p => h.insertIfNew p.1 p.2) ∅)[k]? = m.find? k := by
  rw [foldl_insertIfNew_empty_getElem? Prod.fst Prod.snd, Cedar.Data.Map.find?]
  cases h : m.toList.find? (fun p => p.1 == k) with
  | none => simp
  | some p => simp

/-- Hashes of Cedar's names and entities, for the indices of schemas
(`open scoped Dogwood.Frontend.Index`). -/
scoped instance : Hashable Cedar.Spec.Name := ⟨fun n => hash (n.id, n.path)⟩

/-- See the `Hashable Cedar.Spec.Name` instance. -/
scoped instance : Hashable Cedar.Spec.EntityUID := ⟨fun u => hash (u.ty, u.eid)⟩

/-- Whether no element of the list is in `seen` or repeats, with the elements seen so far in a
hash set. -/
def nodupGo {α : Type} [BEq α] [Hashable α] (seen : Std.HashSet α) : List α → Bool
  | [] => true
  | x :: xs => !seen.contains x && nodupGo (seen.insert x) xs

/-- `List.Nodup`, decided in time linear in the length of the list. -/
def nodupImpl {α : Type} [BEq α] [Hashable α] (l : List α) : Bool := nodupGo ∅ l

theorem nodupGo_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] :
    ∀ (seen : Std.HashSet α) (l : List α),
      nodupGo seen l = true ↔ l.Nodup ∧ ∀ x ∈ l, seen.contains x = false
  | _, [] => by simp [nodupGo]
  | seen, x :: xs => by
    rw [nodupGo, Bool.and_eq_true, nodupGo_iff (seen.insert x) xs, List.nodup_cons]
    simp only [Bool.not_eq_true', Std.HashSet.contains_insert, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hx, hnd, hall⟩
      exact ⟨⟨fun hm => (hall x hm).1 rfl, hnd⟩, hx, fun y hy => (hall y hy).2⟩
    · rintro ⟨⟨hnm, hnd⟩, hx, hall⟩
      exact ⟨hx, hnd, fun y hy => ⟨fun h => hnm (h ▸ hy), hall y hy⟩⟩

/-- **`nodupImpl` decides `List.Nodup`.** -/
theorem nodupImpl_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (l : List α) :
    nodupImpl l = true ↔ l.Nodup := by
  rw [nodupImpl, nodupGo_iff]
  simp

/-- Whether an element satisfying `p` has the key `x` is whether `x` is among the keys of the
elements satisfying `p`. -/
theorem any_and_beq_eq_contains {α : Type} (l : List α) (p : α → Bool) (key : α → String)
    (x : String) :
    (l.any fun n => p n && key n == x) = (Std.HashSet.ofList ((l.filter p).map key)).contains x := by
  rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_map,
    List.mem_filter]
  constructor
  · rintro ⟨n, hn, hp, rfl⟩; exact ⟨n, ⟨hn, hp⟩, rfl⟩
  · rintro ⟨n, ⟨hn, hp⟩, rfl⟩; exact ⟨n, hn, hp, rfl⟩

/-- `List.lookup`, as the first element with the key. -/
theorem lookup_eq_find? {α β : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List (α × β), l.lookup a = (l.find? (·.1 == a)).map Prod.snd
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.lookup, List.find?_cons]
    by_cases h : a = k
    · subst h; simp only [beq_self_eq_true]; rfl
    · have h1 : (a == k) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (k == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [h1, h2]
      exact lookup_eq_find? a rest

/-- `List.lookup` in a list whose values are mapped, each with its key. -/
theorem lookup_map_key {α β γ : Type} [BEq α] [LawfulBEq α] (g : α → β → γ) (k : α) :
    ∀ l : List (α × β), (l.map fun p => (p.1, g p.1 p.2)).lookup k = (l.lookup k).map (g k)
  | [] => rfl
  | (k', v) :: rest => by
    simp only [List.map_cons, List.lookup]
    by_cases h : k = k'
    · subst h; simp
    · have h1 : (k == k') = false := beq_eq_false_iff_ne.mpr h
      simp only [h1]
      exact lookup_map_key g k rest

/-- `List.lookup` in a list whose values are mapped. -/
theorem lookup_map_snd {α β γ : Type} [BEq α] [LawfulBEq α] (g : β → γ) (k : α)
    (l : List (α × β)) : (l.map fun p => (p.1, g p.2)).lookup k = (l.lookup k).map g :=
  lookup_map_key (fun _ => g) k l

/-- `List.lookup` in a list with one binding appended. -/
theorem lookup_append_single {α β : Type} [BEq α] [LawfulBEq α] (U : List (α × β)) (x : α)
    (v : β) (y : α) :
    (U ++ [(x, v)]).lookup y = (U.lookup y).or (if y == x then some v else none) := by
  induction U with
  | nil => cases h : y == x <;> simp [List.lookup, h]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    cases h : y == a <;> simp [List.lookup, h, ih]

/-- A key `List.lookup` finds is the key of an element. -/
theorem mem_of_lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List (α × β)}, (l.lookup a).isSome → ∃ q ∈ l, q.1 = a
  | [], h => by simp at h
  | (k, v) :: rest, h => by
    by_cases hk : a = k
    · exact ⟨(k, v), List.mem_cons_self .., hk.symm⟩
    · have h1 : (a == k) = false := beq_eq_false_iff_ne.mpr hk
      simp only [List.lookup, h1] at h
      obtain ⟨q, hq, he⟩ := mem_of_lookup_isSome h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

/-- A map that fixes every element of a list fixes the list. -/
theorem map_eq_self_of_mem {α : Type} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) :
    l.map f = l :=
  (List.map_congr_left h).trans (List.map_id l)

/-- The number of lookups up to which an implementation scans a list rather than build an index of
it: hashing every element costs more than a few scans. -/
def fewLookups : Nat := 8

/-- A hash map of a list of bindings, the first of each key. -/
def lookupIndex {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) : Std.HashMap α β :=
  l.foldl (fun m p => m.insertIfNew p.1 p.2) ∅

/-- Looking a key up in `lookupIndex l` is `l.lookup`. -/
theorem lookupIndex_getElem? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (l : List (α × β)) (a : α) : (lookupIndex l)[a]? = l.lookup a := by
  rw [lookupIndex, foldl_insertIfNew_empty_getElem? Prod.fst Prod.snd, lookup_eq_find?]

/-- `List.eraseDups` from `seen` on, after `acc`: the elements not seen before, in order, with
the elements seen so far in a hash set (a tail call). -/
def eraseDupsGo {α : Type} [BEq α] [Hashable α] (seen : Std.HashSet α) (acc : Array α) :
    List α → Array α
  | [] => acc
  | x :: xs =>
    if seen.contains x then eraseDupsGo seen acc xs
    else eraseDupsGo (seen.insert x) (acc.push x) xs

/-- `List.eraseDups`, in time linear in the length of the list (`List.eraseDups` compares each
element with every one kept before it). -/
def eraseDupsImpl {α : Type} [BEq α] [Hashable α] (l : List α) : List α :=
  (eraseDupsGo ∅ #[] l).toList

theorem eraseDupsGo_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] :
    ∀ (seen : Std.HashSet α) (acc : Array α) (l : List α),
      (eraseDupsGo seen acc l).toList = acc.toList ++ (l.filter (!seen.contains ·)).eraseDups
  | _, _, [] => by simp [eraseDupsGo]
  | seen, acc, x :: xs => by
    by_cases hx : seen.contains x
    · simp [eraseDupsGo, hx, eraseDupsGo_eq seen acc xs]
    · rw [eraseDupsGo, ite_eq_right_of_eq_false _ _ (by simpa using hx),
        eraseDupsGo_eq (seen.insert x) (acc.push x) xs]
      simp only [List.filter_cons, hx, Bool.not_false, ite_true, List.eraseDups_cons,
        Array.toList_push, List.append_assoc, List.singleton_append, List.filter_filter]
      congr 3
      apply List.filter_congr
      intro y _
      simp only [Std.HashSet.contains_insert, Bool.not_or]
      by_cases hy : y = x
      · subst hy; simp
      · have h1 : (y == x) = false := beq_eq_false_iff_ne.mpr hy
        have h2 : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hy)
        simp [h1, h2]

/-- `eraseDupsImpl` is `List.eraseDups`. -/
theorem eraseDupsImpl_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (l : List α) :
    eraseDupsImpl l = l.eraseDups := by
  rw [eraseDupsImpl, eraseDupsGo_eq]
  have : l.filter (fun x => !(∅ : Std.HashSet α).contains x) = l := by
    induction l <;> simp_all
  simp only [this, List.nil_append]

/-! ### Filtering a list by positions

An implementation that knows the positions of the elements a filter keeps can pick them instead
of testing every element: `filter_eq_filterMap_getElem?`. -/

/-- A list in increasing order with the repeats removed. -/
def dedupSorted : List Nat → List Nat
  | a :: b :: rest => if a = b then dedupSorted (b :: rest) else a :: dedupSorted (b :: rest)
  | l => l

theorem mem_dedupSorted : ∀ {l : List Nat} {x : Nat}, x ∈ dedupSorted l ↔ x ∈ l
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: rest, x => by
    have ih := @mem_dedupSorted (b :: rest) x
    by_cases h : a = b
    · subst h
      simp only [dedupSorted, ite_true, ih, List.mem_cons]
      rw [← or_assoc, or_self]
    · simp only [dedupSorted, h, ite_false, List.mem_cons] at ih ⊢
      rw [ih]

theorem pairwise_dedupSorted : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) →
    (dedupSorted l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    have hr : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp h).2
    have ih := pairwise_dedupSorted hr
    by_cases hab : a = b
    · simp only [dedupSorted, hab, ite_true]; exact ih
    · simp only [dedupSorted, hab, ite_false]
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih⟩
      have hy' := mem_dedupSorted.mp hy
      have hab' : a ≤ b := (List.pairwise_cons.mp h).1 b (by simp)
      rcases List.mem_cons.mp hy' with rfl | hy'
      · omega
      · have := (List.pairwise_cons.mp hr).1 y hy'
        omega

/-- `dedupSorted` from `l` on, after `acc`, whose last element is `last`: a tail call. -/
def dedupSortedGo : List Nat → Nat → Array Nat → Array Nat
  | [], _, acc => acc
  | x :: xs, last, acc =>
    if last = x then dedupSortedGo xs last acc else dedupSortedGo xs x (acc.push x)

/-- `dedupSorted`, with the elements kept in an array (`dedupSorted` is not a tail call, so it
would take stack space linear in the length of the list). -/
def dedupSortedImpl : List Nat → List Nat
  | [] => []
  | x :: xs => (dedupSortedGo xs x #[x]).toList

theorem dedupSorted_cons (x : Nat) : ∀ xs, ∃ t, dedupSorted (x :: xs) = x :: t
  | [] => ⟨[], rfl⟩
  | y :: ys => by
    by_cases h : x = y
    · subst h
      obtain ⟨t, ht⟩ := dedupSorted_cons x ys
      exact ⟨t, by simp only [dedupSorted, ↓reduceIte]; exact ht⟩
    · exact ⟨dedupSorted (y :: ys), by simp [dedupSorted, h]⟩

theorem dedupSortedGo_eq : ∀ (l : List Nat) (a : Nat) (acc : Array Nat),
    (dedupSortedGo l a acc).toList = acc.toList ++ (dedupSorted (a :: l)).tail
  | [], _, _ => by simp [dedupSortedGo, dedupSorted]
  | x :: xs, a, acc => by
    by_cases h : a = x
    · subst h
      simp only [dedupSortedGo, ↓reduceIte]
      rw [dedupSortedGo_eq xs a acc]
      simp only [dedupSorted, ite_true]
    · simp only [dedupSortedGo, h, ↓reduceIte]
      rw [dedupSortedGo_eq xs x (acc.push x)]
      obtain ⟨t, ht⟩ := dedupSorted_cons x xs
      simp only [dedupSorted, h, ite_false, List.tail_cons, Array.toList_push, List.append_assoc,
        List.singleton_append, ht]

@[csimp]
theorem dedupSorted_eq_impl : @dedupSorted = @dedupSortedImpl := by
  funext l
  cases l with
  | nil => rfl
  | cons x xs =>
    rw [dedupSortedImpl, dedupSortedGo_eq]
    obtain ⟨t, ht⟩ := dedupSorted_cons x xs
    simp [ht]

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (by simp),
      filterMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **A filter picks the positions it keeps**: when `Q` lists, in increasing order, the positions
(from `k` on) of the elements of `l` that satisfy `q`, filtering `l` by `q` is reading `l` at the
positions `Q`. -/
theorem filter_eq_filterMap_getElem? {α : Type} (q : α → Bool) :
    ∀ (l : List α) (k : Nat) (Q : List Nat), Q.Pairwise (· < ·) →
      (∀ i, i ∈ Q ↔ k ≤ i ∧ ∃ x, l[i - k]? = some x ∧ q x = true) →
      l.filter q = Q.filterMap fun i => l[i - k]?
  | [], k, Q, _, hQ => by
    cases Q with
    | nil => rfl
    | cons i _ =>
      obtain ⟨_, x, hx, _⟩ := (hQ i).mp (by simp)
      simp at hx
  | x :: xs, k, Q, hP, hQ => by
    have shift : ∀ i, k + 1 ≤ i → (x :: xs)[i - k]? = xs[i - (k + 1)]? := by
      intro i hi
      have : i - k = (i - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]
    by_cases hx : q x = true
    · have hk : k ∈ Q := (hQ k).mpr ⟨Nat.le_refl k, x, by simp, hx⟩
      cases Q with
      | nil => simp at hk
      | cons a Q' =>
        have ha : k ≤ a := ((hQ a).mp (by simp)).1
        have hak : a = k := by
          rcases List.mem_cons.mp hk with h | h
          · exact h.symm
          · have := (List.pairwise_cons.mp hP).1 k h; omega
        subst hak
        have hP' := (List.pairwise_cons.mp hP).2
        have hQ' : ∀ i, i ∈ Q' ↔ a + 1 ≤ i ∧ ∃ y, xs[i - (a + 1)]? = some y ∧ q y = true := by
          intro i
          constructor
          · intro hi
            have hlt := (List.pairwise_cons.mp hP).1 i hi
            obtain ⟨_, y, hy, hqy⟩ := (hQ i).mp (List.mem_cons_of_mem _ hi)
            exact ⟨hlt, y, by rw [← shift i hlt]; exact hy, hqy⟩
          · rintro ⟨hle, y, hy, hqy⟩
            have hm := (hQ i).mpr ⟨by omega, y, by rw [shift i hle]; exact hy, hqy⟩
            rcases List.mem_cons.mp hm with h | h
            · omega
            · exact h
        rw [List.filter_cons_of_pos hx, filter_eq_filterMap_getElem? q xs (a + 1) Q' hP' hQ',
          List.filterMap_cons]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        congr 1
        apply filterMap_congr_mem
        intro i hi
        exact (shift i ((List.pairwise_cons.mp hP).1 i hi)).symm
    · have hk : k ∉ Q := fun h => by
        obtain ⟨_, y, hy, hqy⟩ := (hQ k).mp h
        simp at hy; subst hy; exact hx hqy
      have hQ' : ∀ i, i ∈ Q ↔ k + 1 ≤ i ∧ ∃ y, xs[i - (k + 1)]? = some y ∧ q y = true := by
        intro i
        constructor
        · intro hi
          obtain ⟨hle, y, hy, hqy⟩ := (hQ i).mp hi
          have hne : i ≠ k := fun h => hk (h ▸ hi)
          have hlt : k + 1 ≤ i := by omega
          exact ⟨hlt, y, by rw [← shift i hlt]; exact hy, hqy⟩
        · rintro ⟨hle, y, hy, hqy⟩
          exact (hQ i).mpr ⟨by omega, y, by rw [shift i hle]; exact hy, hqy⟩
      rw [List.filter_cons_of_neg hx, filter_eq_filterMap_getElem? q xs (k + 1) Q hP hQ']
      apply filterMap_congr_mem
      intro i hi
      exact (shift i ((hQ' i).mp hi).1).symm

end Dogwood.Frontend.Index
