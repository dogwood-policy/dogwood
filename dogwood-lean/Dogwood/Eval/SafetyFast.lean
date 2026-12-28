import Std.Data.TreeMap
import Std.Data.HashMap
import Dogwood.Spec.Temporal.Safety

/-!
# Deciding safety in near-linear time

`fastIsSafeB φ` decides `Formula.IsSafe φ`, as `isSafeB` does, in `O(n log n)` for a condition of
size `n`. `isSafeB` recomputes the restriction closure of every `&&` node in rounds, each round
recomputing both operands: on a chain of `n` conjuncts that is about `(n + 1)!`.

## The algorithm

1. **Regions.** A *region* is what is reachable from its root through `&&`, the bodies of
   `formerly` and `previous`, the anchor of `since`, and `exists`: the structure through which
   `Formula.Restricts` propagates. A negation's operand, the left operand of `since`, and an
   aggregate's body each start a *child* region, whose restrictions do not flow back out.
2. **Binders.** Each binder (`exists`, an aggregate's `for` list) gets a fresh id (`Id.bnd`), and
   every occurrence of a name resolves to the id of its nearest binder, or to `Id.free` for a
   free name. With every binder distinct, the restrictions of a region are one Horn system.
3. **The closure.** In a region, a predicate argument `P{ f: x }` and a `tp(x)` are facts, and a
   binding equality restricting `x` is a rule: "the variables of its value side bound in this
   region ⇒ `x`". Its value side's variables bound in an enclosing region are left out: their
   restriction is decided before this region is solved, and the crossing checks (below) require
   it, so they cannot change the answer; and each occurrence is then the premise of at most one
   rule. The premises are collected as the value side is walked (`Env.coll` records which rule
   collects at which depth, and each occurrence of a variable bound there is an edge), and gathered
   into one table before the regions are solved (`Region.addEdges`). A region's closure, from its
   parent's, is solved once: a region without rules restricts its facts, and a region with rules
   is solved by Horn propagation with a counter per rule. The closure is one
   persistent map from id to the depth of the region that restricted it, which a child region
   extends without copying.
4. **The checks.** Every check of `Formula.Safe` is a check that an id is restricted at a depth or
   above:
   * an `exists` binder: in its region;
   * an aggregate's `for` binder: in the aggregate's body region;
   * an occurrence of a variable in a comparison operand: in its region;
   * an occurrence of a variable in a child region of the region of its binder: in the region of
     its binder. These are the checks `Formula.Safe` makes of the free variables of a negation's
     operand, of the left operand of a `since`, and of a comparison's aggregates, distributed to
     the occurrences.

`Dogwood.Thm.Fast.fastIsSafeB_iff` proves that it decides `Formula.IsSafe`, and
`Dogwood.Thm.Fast.fastIsSafeB_eq_isSafeB` that it agrees with `isSafeB`.
-/

namespace Dogwood.Eval.Fast

open Dogwood.Spec Dogwood.Spec.Temporal

/-- A variable: a free name, or the binder numbered `k`. -/
inductive Id where
  | free (x : VarName)
  | bnd (k : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A sequence with constant-time concatenation. -/
inductive Rope (α : Type) where
  | nil
  | one (a : α)
  | app (l r : Rope α)
deriving Inhabited

namespace Rope

variable {α β : Type}

/-- The elements, then `acc`. -/
def toListAux : Rope α → List α → List α
  | nil, acc => acc
  | one a, acc => a :: acc
  | app l r, acc => toListAux l (toListAux r acc)

/-- The elements, in linear time. -/
def toList (r : Rope α) : List α := r.toListAux []

def foldl (f : β → α → β) (init : β) : Rope α → β
  | nil => init
  | one a => f init a
  | app l r => r.foldl f (l.foldl f init)

/-- Concatenation, without the empty ropes. -/
def cat : Rope α → Rope α → Rope α
  | nil, r => r
  | l, nil => l
  | l, r => app l r

def all (p : α → Bool) : Rope α → Bool
  | nil => true
  | one a => p a
  | app l r => l.all p && r.all p

end Rope

/-- A region: its facts, its rules (conclusion, rule number), its checks (an id, and the deepest
region depth that may have restricted it), the premises it finds of its own rules or of the
rules of enclosing regions (rule number, premise), and its child regions. A rule's premises are
found where its value side's variables occur, which may be in the rule's region or a region
below it; `Region.addEdges` gathers them for every rule before the regions are solved. -/
structure Region where
  facts : Rope Id := .nil
  rules : Rope (Id × Nat) := .nil
  checks : Rope (Id × Nat) := .nil
  edges : Rope (Nat × Id) := .nil
  children : Rope Region := .nil
deriving Inhabited

def Region.app (a b : Region) : Region :=
  ⟨a.facts.cat b.facts, a.rules.cat b.rules, a.checks.cat b.checks, a.edges.cat b.edges,
    a.children.cat b.children⟩

/-- A name in scope: its id, and the depth of the region that binds it; `none` for a binder
inside an aggregate of a predicate argument, which `Formula.Safe` does not inspect. -/
structure Bind where
  id : Id
  depth : Option Nat

/-- The names in scope, and, by depth, the rule whose value side is being walked: a variable
occurring there and bound at that depth is one of the rule's premises. -/
structure Env where
  map : Std.TreeMap VarName Bind compare := {}
  coll : Std.TreeMap Nat Nat compare := {}

def Env.get? (env : Env) (x : VarName) : Option Bind := env.map.get? x

def Env.insert (env : Env) (x : VarName) (b : Bind) : Env := ⟨env.map.insert x b, env.coll⟩

/-- Collects, for the rule numbered `r`, the variables bound at depth `d`. -/
def Env.collect (env : Env) (d r : Nat) : Env := ⟨env.map, env.coll.insert d r⟩

/-- What `x` resolves to: its binder, or itself, free, at depth 0, the depth of the leaf. -/
def Env.res (env : Env) (x : VarName) : Bind := (env.get? x).getD ⟨.free x, some 0⟩

/-- The checks of an occurrence of `x` at depth `d`: an occurrence below the region of its
binder must be restricted there; an occurrence in a comparison operand (`reads`) must be
restricted. -/
def occChecks (env : Env) (d : Nat) (reads : Bool) (x : VarName) : Rope (Id × Nat) :=
  let b := env.res x
  match b.depth with
  | none => .nil
  | some e => if e < d then .one (b.id, e) else if reads then .one (b.id, d) else .nil

/-- The premise an occurrence of `x` is: one of the premises of the rule collecting at its
binder's depth, if any. -/
def occEdges (env : Env) (x : VarName) : Rope (Nat × Id) :=
  let b := env.res x
  match b.depth with
  | none => .nil
  | some e =>
    match env.coll.get? e with
    | some r => .one (r, b.id)
    | none => .nil

/-- An occurrence of `x` at depth `d`, as a region: its checks and its premise. -/
def occ (env : Env) (d : Nat) (reads : Bool) (x : VarName) : Region :=
  { checks := occChecks env d reads x, edges := occEdges env x }

/-- `dom`'s names, bound and never checked. -/
def hide (env : Env) : List Binder → Env
  | [] => env
  | b :: dom => hide (env.insert b.name ⟨.free "", none⟩) dom

/-- `dom`'s names, bound to fresh ids at depth `e`. -/
def bindDom (env : Env) (e : Nat) : List Binder → Nat → Env × Nat
  | [], k => (env, k)
  | b :: dom, k => bindDom (env.insert b.name ⟨.bnd k, some e⟩) e dom (k + 1)

/-- The checks that `dom`'s names are restricted at depth `e`. -/
def domChecks (env : Env) (e : Nat) : List Binder → Rope (Id × Nat)
  | [] => .nil
  | b :: dom => .app (.one ((env.res b.name).id, e)) (domChecks env e dom)

mutual

/-- A term that `Formula.Safe` does not inspect: its occurrences only. -/
def fvT (env : Env) (d : Nat) : Term → Region
  | .var x => occ env d false x
  | .agg a => fvA env d a
  | .arith _ l r => (fvT env d l).app (fvT env d r)
  | _ => {}

def fvA (env : Env) (d : Nat) : Aggregate → Region
  | .count dom body | .sum _ dom body => fvF (hide env dom) d body

def fvF (env : Env) (d : Nat) : Formula → Region
  | .and φ ψ | .since φ _ ψ => (fvF env d φ).app (fvF env d ψ)
  | .not φ | .formerly _ φ | .previous _ φ => fvF env d φ
  | .pred _ _ args => fvArgs env d args
  | .cmp _ l r => (fvT env d l).app (fvT env d r)
  | .exist x φ => fvF (env.insert x.name ⟨.free "", none⟩) d φ
  | .tp x => occ env d false x

def fvArgs (env : Env) (d : Nat) : List (Path × Term) → Region
  | [] => {}
  | (_, t) :: args => (fvT env d t).app (fvArgs env d args)

end

/-- Whether the value side of a binding equality restricting `x` is its left operand
(`valueSide`). -/
def valueLeft (x : VarName) : Term → Bool
  | .var z => z != x
  | _ => true

mutual

/-- A comparison operand at depth `d`, with the next fresh id `k`. -/
def bT (env : Env) (d : Nat) : Term → Nat → Nat × Region
  | .var x, k => (k, occ env d true x)
  | .agg a, k => bA env d a k
  | .arith _ l r, k =>
    let (k, a) := bT env d l k
    let (k, b) := bT env d r k
    (k, a.app b)
  | _, k => (k, {})

/-- An aggregate: its body is a child region, which restricts its `for` names. -/
def bA (env : Env) (d : Nat) : Aggregate → Nat → Nat × Region
  | .count dom body, k | .sum _ dom body, k =>
    let (env', k) := bindDom env (d + 1) dom k
    let (k, c) := bF env' (d + 1) body k
    (k, { children := .one { c with checks := .app c.checks (domChecks env' (d + 1) dom) } })

/-- A condition in the region at depth `d`, with the next fresh id `k`. A binding equality is
the rule numbered `k`, and collects its premises while its value side is walked. -/
def bF (env : Env) (d : Nat) : Formula → Nat → Nat × Region
  | .and φ ψ, k =>
    let (k, a) := bF env d φ k
    let (k, b) := bF env d ψ k
    (k, a.app b)
  | .not φ, k =>
    let (k, c) := bF env (d + 1) φ k
    (k, { children := .one c })
  | .formerly _ φ, k | .previous _ φ, k => bF env d φ k
  | .since φ _ ψ, k =>
    let (k, a) := bF env d ψ k
    let (k, c) := bF env (d + 1) φ k
    (k, a.app { children := .one c })
  | .pred _ _ args, k => (k, bArgs env d args)
  | .tp x, k =>
    (k, { facts := .one (env.res x).id, checks := occChecks env d false x, edges := occEdges env x
        })
  | .cmp op l r, k =>
    match op, eqRestricted? l r with
    | .eq, some x =>
      let vl := valueLeft x l
      let (k', a) := bT (if vl then env.collect d k else env) d l (k + 1)
      let (k'', b) := bT (if vl then env else env.collect d k) d r k'
      (k'', (({ rules := .one ((env.res x).id, k) } : Region).app a).app b)
    | _, _ =>
      let (k', a) := bT env d l k
      let (k'', b) := bT env d r k'
      (k'', a.app b)
  | .exist x φ, k =>
    let (k', a) := bF (env.insert x.name ⟨.bnd k, some d⟩) d φ (k + 1)
    (k', a.app { checks := .one (.bnd k, d) })

/-- A predicate's arguments: a variable is a fact; every argument's occurrences are checked. -/
def bArgs (env : Env) (d : Nat) : List (Path × Term) → Region
  | [] => {}
  | (_, .var x) :: args =>
    ({ facts := .one (env.res x).id, checks := occChecks env d false x, edges := occEdges env x } :
      Region).app (bArgs env d args)
  | (_, t) :: args => (fvT env d t).app (bArgs env d args)

end

mutual

/-- Adds the premises the region and its children found to the table of every rule's
premises. -/
def Region.addEdges (t : Array (List Id)) : Region → Array (List Id)
  | ⟨_, _, _, edges, children⟩ =>
    Region.addEdgesAll (edges.foldl (fun t (r, p) => t.modify r (p :: ·)) t) children

def Region.addEdgesAll (t : Array (List Id)) : Rope Region → Array (List Id)
  | .nil => t
  | .one R => R.addEdges t
  | .app a b => Region.addEdgesAll (Region.addEdgesAll t a) b

end

/-! ## Solving the regions -/

/-- The restricted ids, each with the depth of the region that restricted it. -/
structure Levels where
  free : Std.TreeMap VarName Nat compare := {}
  bnd : Std.TreeMap Nat Nat compare := {}

def Levels.get? (lv : Levels) : Id → Option Nat
  | .free x => lv.free.get? x
  | .bnd k => lv.bnd.get? k

def Levels.insert (lv : Levels) (i : Id) (l : Nat) : Levels :=
  match i with
  | .free x => { lv with free := lv.free.insert x l }
  | .bnd k => { lv with bnd := lv.bnd.insert k l }

/-- Rules waiting on an id, by rule index, once per occurrence of the id among its premises. -/
structure Watch where
  free : Std.HashMap VarName (List Nat) := {}
  bnd : Std.HashMap Nat (List Nat) := {}

def Watch.get (w : Watch) : Id → List Nat
  | .free x => w.free.getD x []
  | .bnd k => w.bnd.getD k []

def Watch.add (w : Watch) (i : Id) (r : Nat) : Watch :=
  match i with
  | .free x => { w with free := w.free.insert x (r :: w.free.getD x []) }
  | .bnd k => { w with bnd := w.bnd.insert k (r :: w.bnd.getD k []) }

/-- The premises of rule `k` not yet restricted: their number, and the watch lists. -/
def initRule (lv : Levels) (k : Nat) : List Id → Nat → Watch → Nat × Watch
  | [], n, w => (n, w)
  | p :: ps, n, w =>
    if (lv.get? p).isNone then initRule lv k ps (n + 1) (w.add p k) else initRule lv k ps n w

/-- Every rule's counter, the watch lists, and the conclusions of the rules whose premises are
all restricted. -/
def initRules (lv : Levels) : List (Id × List Id) → Nat → Array Nat → Watch → List Id →
    Array Nat × Watch × List Id
  | [], _, cnt, w, zs => (cnt, w, zs)
  | (c, ps) :: rs, k, cnt, w, zs =>
    let (n, w) := initRule lv k ps 0 w
    initRules lv rs (k + 1) (cnt.push n) w (if n == 0 then c :: zs else zs)

/-- Restricts `v` at depth `d`, and pushes it to be propagated, unless it is restricted. -/
def mark (d : Nat) (s : Levels × List Id) (v : Id) : Levels × List Id :=
  if (s.1.get? v).isSome then s else (s.1.insert v d, v :: s.2)

/-- One premise of each rule in `ks` is now restricted: decrements their counters, and marks the
conclusion of each rule whose counter reaches zero. -/
def decr (rs : Array (Id × List Id)) (d : Nat) : List Nat → Array Nat → Levels × List Id →
    Array Nat × (Levels × List Id)
  | [], cnt, s => (cnt, s)
  | k :: ks, cnt, s =>
    let n := cnt[k]! - 1
    decr rs d ks (cnt.set! k n) (if n == 0 then mark d s rs[k]!.1 else s)

/-- Propagates the marked ids, each once; `fuel` bounds the ids marked. -/
def propagate (rs : Array (Id × List Id)) (d : Nat) (w : Watch) :
    Nat → Array Nat → Levels → List Id → Levels
  | 0, _, lv, _ => lv
  | _ + 1, _, lv, [] => lv
  | f + 1, cnt, lv, v :: st =>
    let (cnt, lv, st) := decr rs d (w.get v) cnt (lv, st)
    propagate rs d w f cnt lv st

/-- The closure of a region with rules at depth `d`, from the closure `lv` of its parent: Horn
propagation, one counter per rule (its premises not yet restricted) and one watch list per id.
An id is marked (restricted at `d` and pushed) at most once, a fact or a rule's conclusion, so the
propagation pops at most one id per fact and rule. -/
def closeRules (lv : Levels) (d : Nat) (facts : Rope Id) (rs : List (Id × List Id)) : Levels :=
  let fs := facts.toList
  let (cnt, w, zs) := initRules lv rs 0 #[] {} []
  let s := zs.foldl (mark d) (fs.foldl (mark d) (lv, []))
  propagate rs.toArray d w (fs.length + rs.length) cnt s.1 s.2

/-- The closure of a region at depth `d`, from the closure `lv` of its parent. A region without
rules, as most are, only restricts its facts. -/
def close (lv : Levels) (d : Nat) (facts : Rope Id) : List (Id × List Id) → Levels
  | [] => facts.foldl (fun lv i => if (lv.get? i).isSome then lv else lv.insert i d) lv
  | rs => closeRules lv d facts rs

/-- A region's rules, with their premises. -/
def Region.prog (tbl : Nat → List Id) (R : Region) : List (Id × List Id) :=
  R.rules.toList.map fun (c, r) => (c, tbl r)

/-- The closure `close` computes, as a relation: the least set containing `T` and the facts,
closed under the rules. Not used to compute; the proofs state `close`'s result with it. -/
inductive Cl (facts : List Id) (rules : List (Id × List Id)) (T : Id → Prop) : Id → Prop
  | base {i} : T i → Cl facts rules T i
  | fact {i} : i ∈ facts → Cl facts rules T i
  | rule {c ps} : (c, ps) ∈ rules → (∀ p ∈ ps, Cl facts rules T p) → Cl facts rules T c

/-- A region's own closure, its rules having the premises `tbl`. -/
abbrev Region.Cl (tbl : Nat → List Id) (R : Region) (T : Id → Prop) : Id → Prop :=
  Fast.Cl R.facts.toList (R.prog tbl) T

/-- The region and its children are safe, from the closure `lv` of its parent, the rules having
the premises `tbl`. -/
def solve (tbl : Nat → List Id) (lv : Levels) (d : Nat) : Region → Bool
  | R@⟨facts, _, checks, _, children⟩ =>
    let lv := close lv d facts (R.prog tbl)
    checks.all (fun (i, m) => match lv.get? i with | some l => l ≤ m | none => false) &&
      solveAll lv (d + 1) children
where
  solveAll (lv : Levels) (e : Nat) : Rope Region → Bool
    | .nil => true
    | .one r => solve tbl lv e r
    | .app l r => solveAll lv e l && solveAll lv e r

/-- `Formula.IsSafe`, decided in near-linear time. -/
def fastIsSafeB (φ : Formula) : Bool :=
  let (n, R) := bF {} 0 φ 0
  let tbl := R.addEdges (Array.replicate n [])
  solve (fun r => tbl[r]!) {} 0 R

end Dogwood.Eval.Fast
