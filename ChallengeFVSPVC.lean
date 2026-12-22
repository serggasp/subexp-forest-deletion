module

public import Mathlib
public import Cslib

@[expose] public section

/-!
# Deterministic Feedback Vertex Set and r-Path Vertex Cover: statements

* `fvs_correct_and_time`: deterministic Feedback Vertex Set in time
  `2^k · 2^{C · gWW k} (|G| + 2)^C`, given the kernel of Cao, Chen and Liu and the algorithm of
  Wu and Wang (`Admissible`);
* `pvc_correct_and_time`, `pvcSearch_correct_and_time`: 3-Path Vertex Cover, decision and search,
  in time `2^{C · satExp k} (|G| + 2)^C`, given a kernel with at most `5k` vertices and the Ring
  CSP counting algorithm (`PVCAdmissible`);
* `rpvc_correct_and_time`: r-Path Vertex Cover for every fixed `r` in time
  `2^{C · hsExp k} (|G| + 2)^C`, given the deterministic d-Hitting Set algorithm of Kundu,
  Panolan, Saurabh, Xue and Zehavi (`RPVCAdmissible`).

Each `*_exists` theorem shows that the corresponding hypotheses can be met. Running time is
measured in Algolean's query model (`Prog`, `Model`, `Prog.time`, repeated below): queries have
declared costs, pure Lean code is free, and polynomial bookkeeping is charged as `step` queries.

Definitions marked `(aux)` are not used by the compared theorems: they are repeated so that
the auxiliary `match` functions and proofs that Lean shares within a module get the same names as
in `SubexpDeletion/Defs.lean`. See `README.md` for the full account.
-/

section -- From Algolean (`Algolean/AddWriter/Basic.lean`, commit 990b18b)
namespace Algolean
/-- A value of type `α` together with an accumulated cost of type `w`. -/
@[ext]
structure AddWriter (w : Type*) (α : Type*) where
  /-- The return value of the computation -/
  ret : α
  /-- The accumulated tell cost of the computation -/
  tell : w
namespace AddWriter
/-- A value with cost zero. -/
protected def pure [Zero T] {α} (a : α) : AddWriter T α :=
  ⟨a, 0⟩
instance [Zero T] : Pure (AddWriter T) where
  pure := AddWriter.pure
/-- Sequential composition; the costs add up. -/
protected def bind {α β} [Add T] (m : AddWriter T α) (f : α → AddWriter T β) : AddWriter T β :=
  let r := f m.ret
  ⟨r.ret, m.tell + r.tell⟩
instance [Add T] : Bind (AddWriter T) where
  bind := AddWriter.bind
instance : Functor (AddWriter T) where
  map f x := ⟨f x.ret, x.tell⟩
instance [Add T] : Seq (AddWriter T) where
  seq f x := ⟨f.ret (x ()).ret, f.tell + (x ()).tell⟩
instance [Add T] : SeqLeft (AddWriter T) where
  seqLeft x y := ⟨x.ret, x.tell + (y ()).tell⟩
instance [Add T] : SeqRight (AddWriter T) where
  seqRight x y := ⟨(y ()).ret, x.tell + (y ()).tell⟩
instance [AddZero T] : Monad (AddWriter T) where
  pure := Pure.pure
  bind := Bind.bind
  map := Functor.map
  seq := Seq.seq
  seqLeft := SeqLeft.seqLeft
  seqRight := SeqRight.seqRight
end AddWriter
end Algolean
end

section -- From Algolean (`Algolean/QueryModel.lean`, commit 990b18b)
namespace Algolean.Algorithms
open Cslib
/-- A model of the queries `QType`: the result and the cost of each query. -/
structure Model (QType : Type u → Type v) (Cost : Type w) where
  /-- Evaluates a query `q : Q ι` to return a result of type `ι`. -/
  evalQuery : QType ι → ι
  /-- The cost of a query. -/
  cost : QType ι → Cost
/-- lift `Model.cost` to `AddWriter Cost ι` -/
abbrev Model.timeQuery
    (M : Model Q Cost) (x : Q ι) : AddWriter Cost ι :=
  AddWriter.mk (M.evalQuery x) (M.cost x)
/-- Programs: the free monad (CSLib's `FreeM`) over the query type `Q`. -/
abbrev Prog Q α := Cslib.FreeM Q α
/-- The result of running `P` when every query is answered by `M`. -/
def Prog.eval
    (P : Prog Q α) (M : Model Q Cost) : α :=
  Id.run <| P.liftM fun x => pure (M.evalQuery x)
/-- The running time of `P` under `M`: the sum of the costs of the queries it makes. -/
def Prog.time [AddZero Cost]
    (P : Prog Q α) (M : Model Q Cost) : Cost :=
  (P.liftM M.timeQuery).tell
end Algorithms
end Algolean
end

section -- From `SubexpDeletion/Basic.lean` (definitions used by all three Challenge files)
open Finset
namespace SubexpDeletion
/-- A finite multigraph: each edge `e : E` has an unordered pair of ends. -/
structure MGraph (V E : Type*) where
  ends : E → Sym2 V
namespace MGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)
open Classical in
/-- The edges of the induced subgraph `G[X]`: edges with both ends in `X`. -/
noncomputable def edgesIn (X : Finset V) : Finset E :=
  univ.filter (fun e => ∀ v ∈ G.ends e, v ∈ X)
/-- The connectivity relation of `G[X]` as a simple graph on `V`:
`u ~ v` iff `u ≠ v` are in `X` and some edge has ends `u, v`.
Vertices outside `X` are isolated. -/
def adjGraph (X : Finset V) : SimpleGraph V where
  Adj u v := u ∈ X ∧ v ∈ X ∧ u ≠ v ∧ ∃ e, G.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨hu, hv, huv, e, he⟩ => ⟨hv, hu, huv.symm, e, by rw [he, Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩
open Classical in
/-- The vertex set of the component of `G[X]` containing `v`. -/
noncomputable def compVerts (X : Finset V) (v : V) : Finset V :=
  X.filter (fun w => (G.adjGraph X).Reachable v w)
open Classical in
/-- The edges of the component of `G[X]` containing `v`. -/
noncomputable def compEdges (X : Finset V) (v : V) : Finset E :=
  (G.edgesIn X).filter (fun e => ∀ w ∈ G.ends e, w ∈ G.compVerts X v)
/-- `G[X] ∈ Π_r`: every component `C` of `G[X]` has excess
`|E(C)| - |V(C)| + 1 ≤ r`, written without subtraction. `Π_0` is the
class of forests and `Π_1` the class of pseudoforests. -/
def InPi (r : ℕ) (X : Finset V) : Prop :=
  ∀ v ∈ X, (G.compEdges X v).card + 1 ≤ (G.compVerts X v).card + r
end MGraph
end SubexpDeletion
end

section -- From `SubexpDeletion/FVS.lean` (definitions used by all three Challenge files)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
/-- A multigraph with vertices `Fin n` and edges `Fin m`, as algorithm input. -/
structure Graph where
  n : ℕ
  m : ℕ
  ends : Fin m → Sym2 (Fin n)
namespace Graph
/-- The underlying `MGraph`. -/
def toM (G : Graph) : MGraph (Fin G.n) (Fin G.m) := ⟨G.ends⟩
/-- Input length `|I| = n + m` (every edge occurrence is listed). -/
def size (G : Graph) : ℕ := G.n + G.m
end Graph
end SubexpDeletion
end

section -- From `SubexpDeletion/RingCSP.lean` (definitions used by all three Challenge files)
open Finset
namespace SubexpDeletion
/-- A literal: variable `var`, positive if `pos`. -/
structure Lit where
  var : ℕ
  pos : Bool
deriving DecidableEq
namespace Lit
/-- The value of the literal under `α`. -/
def eval (α : ℕ → Bool) (l : Lit) : Bool := if l.pos then α l.var else !α l.var
end Lit
/-- A clause is a disjunction of literals; a CNF a conjunction of clauses. -/
abbrev Clause := List Lit
abbrev CNF := List Clause
namespace CNF
/-- `α` satisfies `φ`: every clause has a true literal. -/
def Sat (α : ℕ → Bool) (φ : CNF) : Prop := ∀ c ∈ φ, ∃ l ∈ c, l.eval α = true
/-- Every variable of `φ` is below `N`. -/
def VarsLt (N : ℕ) (φ : CNF) : Prop := ∀ c ∈ φ, ∀ l ∈ c, l.var < N
/-- An assignment of the variables below `N`, extended by `false`. -/
def extend {N : ℕ} (α : Fin N → Bool) : ℕ → Bool :=
  fun i => if h : i < N then α ⟨i, h⟩ else false
end CNF
/-- A set of constraints: clauses `cls` and at-most-one constraints `amo`. -/
structure Constraints where
  cls : CNF
  amo : List (List Lit)
namespace Constraints
/-- `α` satisfies `Γ`: every clause has a true literal, and every
at-most-one constraint has at most one true entry (with multiplicity). -/
def Sat (α : ℕ → Bool) (Γ : Constraints) : Prop :=
  Γ.cls.Sat α ∧ ∀ a ∈ Γ.amo, a.countP (fun l => l.eval α) ≤ 1
end Constraints
/-- The value `Σ_{i < N} a_i x_i` of the linear form with coefficient list
`a` (coefficient `a.getD i 0` for variable `i`). -/
def linVal (N : ℕ) (a : List ℕ) (α : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, a.getD i.val 0 * (α i).toNat
/-- All coefficients of the forms are at most `W`. -/
def CoeffLe (forms : List (List ℕ)) (W : ℕ) : Prop := ∀ a ∈ forms, ∀ x ∈ a, x ≤ W
open Classical in
/-- `N_v(Γ)`: the number of assignments of the variables below `N` that
satisfy `Γ` and give the forms the values `v`. -/
noncomputable def numV (N : ℕ) (Γ : Constraints) (forms : List (List ℕ)) (v : List ℕ) : ℕ :=
  (univ.filter (fun α : Fin N → Bool =>
    Γ.Sat (CNF.extend α) ∧ forms.map (fun a => linVal N a α) = v)).card
end SubexpDeletion
end

section -- From `SubexpDeletion/Randomized.lean` (definitions used by ChallengePD and ChallengeAFD)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
universe v
inductive WithCoins (Q : Type → Type v) : Type → Type (max 1 v) where -- (aux)
  | det {ι : Type} (q : Q ι) : WithCoins Q ι
  | sample (p n : ℕ) : WithCoins Q (Fin (n + 1))
abbrev detQ {Q : Type → Type v} {ι : Type} (q : Q ι) : Prog (WithCoins Q) ι := -- (aux)
  FreeM.lift (WithCoins.det q)
def firstSome {Q : Type → Type v} {α β : Type} (l : List β) -- (aux)
    (f : β → Prog Q (Option α)) : Prog Q (Option α) :=
  match l with
  | [] => pure none
  | b :: bs => do
      let r ← f b
      match r with
      | some a => pure (some a)
      | none => firstSome bs f
end SubexpDeletion
end

section -- From `SubexpDeletion/FVS.lean` (definitions used by ChallengeAFD and ChallengeFVSPVC)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
namespace Graph
/-- `S` is a feedback vertex set of `G[U]`: `S ⊆ U` and `G[U \ S]` is a forest. -/
def IsFVSOn (G : Graph) (U S : Finset (Fin G.n)) : Prop :=
  S ⊆ U ∧ G.toM.InPi 0 (U \ S)
open Classical in
/-- `G[U]` is simple: no loop and no two parallel edges inside `U`. -/
def SimpleOn (G : Graph) (U : Finset (Fin G.n)) : Prop :=
  (∀ e ∈ G.toM.edgesIn U, ¬ (G.ends e).IsDiag) ∧
    ∀ e ∈ G.toM.edgesIn U, ∀ e' ∈ G.toM.edgesIn U, G.ends e = G.ends e' → e = e'
end Graph
namespace FVSAlg
/-- Subdivide every edge: edge `e` with ends `u, v` becomes the path
`u – (n + e) – v` (edges `2e` and `2e + 1`). A loop at `v` becomes two
parallel edges between `v` and `n + e`. -/
noncomputable def subdivide (G : Graph) : Graph where
  n := G.n + G.m
  m := 2 * G.m
  ends j :=
    let e : Fin G.m := ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩
    let p := (G.ends e).out
    let w : Fin (G.n + G.m) := ⟨G.n + e.val, Nat.add_lt_add_left e.isLt G.n⟩
    if j.val % 2 = 0 then s(Fin.castAdd G.m p.1, w) else s(w, Fin.castAdd G.m p.2)
open Classical in
/-- Map a vertex set of `subdivide G` back to `G`: an original vertex to
itself, the subdivision vertex of edge `e` to one end of `e`. -/
noncomputable def project (G : Graph) (S : Finset (Fin (G.n + G.m))) : Finset (Fin G.n) :=
  S.image (fun v => if h : v.val < G.n then ⟨v.val, h⟩
    else (G.ends ⟨v.val - G.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) v.isLt⟩).out.1)
open Classical in
/-- The vertices of `G` with a loop, as vertices of `subdivide G`. -/
noncomputable def loopVerts (G : Graph) : Finset (Fin (G.n + G.m)) :=
  (univ.filter (fun v : Fin G.n => ∃ e, G.ends e = s(v, v))).image (Fin.castAdd G.m)
end FVSAlg
end SubexpDeletion
end

section -- From `SubexpDeletion/Randomized.lean` (definitions used by ChallengePD)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
universe v
section IterComp
variable {Q : Type → Type v}
open Classical in
noncomputable def iterUpTo (stepQ : Graph → Q Unit) -- (aux)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k : ℕ) : ℕ → Prog (WithCoins Q) (Option (Finset (Fin G.n)))
  | 0 => pure (some ∅)
  | i + 1 => do
      detQ (stepQ G)
      let r ← iterUpTo stepQ comp G k i
      match r with
      | none => pure none
      | some S =>
        let A0 := S ∪ univ.filter (fun v : Fin G.n => v.val = i)
        if A0.card ≤ k then pure (some A0)
        else comp G (univ.filter (fun v : Fin G.n => v.val < i + 1)) A0 k i
end IterComp
end SubexpDeletion
end

section -- From `SubexpDeletion/FVS.lean` (definitions used by ChallengeFVSPVC)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
namespace Graph
/-- `S` is a feedback vertex set of `G`. -/
def IsFVS (G : Graph) (S : Finset (Fin G.n)) : Prop := G.IsFVSOn univ S
end Graph
/-- `g(x) = x (log log x)^2 / √(log x)`, shifted by 16 inside the logarithms
so that it is defined and non-negative for all `x ≥ 0`; for large `x` the
shift changes `g` by a factor tending to 1. -/
noncomputable def gWW (x : ℝ) : ℝ :=
  x * Real.log (Real.log (x + 16)) ^ 2 / Real.sqrt (Real.log (x + 16))
/-- Output of the Cao–Chen–Liu kernel: an instance `(G'[U'], X', k')` of
Disjoint Feedback Vertex Set. -/
structure KernelOut where
  G' : Graph
  U' : Finset (Fin G'.n)
  X' : Finset (Fin G'.n)
  k' : ℕ
/-- A solution of the Disjoint FVS instance `(G[U], X, k)`. -/
def Graph.IsDisjointSol (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ)
    (S : Finset (Fin G.n)) : Prop :=
  Disjoint S X ∧ S.card ≤ k ∧ G.IsFVSOn U S
/-- The queries available to the FVS algorithm. -/
inductive FVSOps : Type → Type where
  /-- `thm:wuwang`: a minimum feedback vertex set of `G[U]` disjoint from `P`. -/
  | wuWang (G : Graph) (U P : Finset (Fin G.n)) : FVSOps (Option (Finset (Fin G.n)))
  /-- `thm:ccl`: the kernel of the Disjoint FVS instance `(G[U], X, k)`,
  or `none` if the kernelization answers NO. -/
  | kernel (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ) : FVSOps (Option KernelOut)
  /-- `thm:ccl`, lifting: a kernel solution `S'` to a solution of `(G[U], X, k)`. -/
  | lift (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ) (K : KernelOut)
      (S' : Finset (Fin K.G'.n)) : FVSOps (Finset (Fin G.n))
  /-- One round of our own polynomial-time bookkeeping on (an instance built from) `G`. -/
  | step (G : Graph) : FVSOps Unit
/-- The precondition of `thm:ccl`: `(G[U], X, k)` is a Disjoint FVS instance
with `G[U]` simple, `X ⊆ U`, `|X| = k + 1` and `G[U \ X]` a forest. -/
def CCLPre (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ) : Prop :=
  G.SimpleOn U ∧ X ⊆ U ∧ X.card = k + 1 ∧ G.toM.InPi 0 (U \ X)
/-- A model meets the cited specifications and charges our own steps
polynomially.
* `thm:wuwang` (Wu–Wang, Theorem 1): on a simple `G[U]` with `P ⊆ U`, the
  answer is a minimum feedback vertex set of `G[U]` disjoint from `P`, or
  `none` if there is none, at cost `|I|^{O(1)} · 2^{O(g(|U|))}`. (Reading
  `G` costs `|I|^{O(1)}`; the exponential part depends on the number `|U|`
  of vertices of the instance.)
* `thm:ccl` (Cao–Chen–Liu, Theorem 2.6, and the lifting paragraph after
  it): under `CCLPre`, the kernelization either answers NO (`none`, only
  on NO-instances; a kernel with `|U'| ≤ 4k'` cannot express NO when
  `k' = 0`) or returns an equivalent instance with `k' ≤ k`,
  `G'[U']` simple, `X' ⊆ U'` and `|U'| ≤ 4k'`, of polynomial size and at
  polynomial cost; `lift` maps kernel solutions to solutions at polynomial
  cost. -/
structure Admissible (M : Model FVSOps ℕ) : Prop where
  ww_correct : ∀ (G : Graph) (U P : Finset (Fin G.n)), G.SimpleOn U → P ⊆ U →
    match M.evalQuery (FVSOps.wuWang G U P) with
    | none => ¬ ∃ S, Disjoint S P ∧ G.IsFVSOn U S
    | some S => Disjoint S P ∧ G.IsFVSOn U S ∧
        ∀ S', Disjoint S' P → G.IsFVSOn U S' → S.card ≤ S'.card
  ww_cost : ∃ C : ℕ, ∀ (G : Graph) (U P : Finset (Fin G.n)), G.SimpleOn U → P ⊆ U →
    (M.cost (FVSOps.wuWang G U P) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C * 2 ^ (C * gWW U.card)
  ccl_no : ∀ (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ), CCLPre G U X k →
    M.evalQuery (FVSOps.kernel G U X k) = none → ¬ ∃ S, G.IsDisjointSol U X k S
  ccl_correct : ∀ (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ), CCLPre G U X k →
    ∀ K, M.evalQuery (FVSOps.kernel G U X k) = some K →
    K.k' ≤ k ∧ K.G'.SimpleOn K.U' ∧ K.X' ⊆ K.U' ∧ K.U'.card ≤ 4 * K.k' ∧
      ((∃ S, G.IsDisjointSol U X k S) ↔ ∃ S', K.G'.IsDisjointSol K.U' K.X' K.k' S') ∧
      ∀ S', K.G'.IsDisjointSol K.U' K.X' K.k' S' →
        G.IsDisjointSol U X k (M.evalQuery (FVSOps.lift G U X k K S'))
  ccl_cost : ∃ C : ℕ, ∀ (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ), CCLPre G U X k →
    (M.cost (FVSOps.kernel G U X k) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C ∧
      ∀ K, M.evalQuery (FVSOps.kernel G U X k) = some K →
        (K.G'.size : ℝ) ≤ ((G.size : ℝ) + 2) ^ C ∧
        ∀ S', (M.cost (FVSOps.lift G U X k K S') : ℝ) ≤ ((G.size : ℝ) + 2) ^ C
  step_cost : ∃ C : ℕ, ∀ G : Graph, (M.cost (FVSOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C
namespace FVSAlg
open Classical in
/-- Try the guesses `Y` in order: kernelize `(G[U \ Y], A₀ \ Y, k - |Y|)`,
solve the kernel with `X'` (the image of `A₀ \ Y`) retained, and lift. -/
noncomputable def tryGuesses (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) :
    List (Finset (Fin G.n)) → Prog FVSOps (Option (Finset (Fin G.n)))
  | [] => pure none
  | Y :: Ys => do
      FreeM.lift (FVSOps.step G)
      let oK ← FreeM.lift (FVSOps.kernel G (U \ Y) (A0 \ Y) (k - Y.card))
      match oK with
      | none => tryGuesses G U A0 k Ys
      | some K => do
        let r ← FreeM.lift (FVSOps.wuWang K.G' K.U' K.X')
        match r with
        | none => tryGuesses G U A0 k Ys
        | some S' =>
          if S'.card ≤ K.k' then do
            let S ← FreeM.lift (FVSOps.lift G (U \ Y) (A0 \ Y) (k - Y.card) K S')
            pure (some (S ∪ Y))
          else tryGuesses G U A0 k Ys
open Classical in
/-- The compression step: `A₀ ⊆ U` with `|A₀| = k + 1` and `G[U \ A₀]` a
forest; every `Y ⊆ A₀` with `|Y| ≤ k` is a guess for `S ∩ A₀`. -/
noncomputable def compress (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) :
    Prog FVSOps (Option (Finset (Fin G.n))) :=
  tryGuesses G U A0 k (A0.powerset.filter (fun Y => Y.card ≤ k)).toList
open Classical in
/-- Iterative compression (`lem:itercomp`) over the vertices of `U` in the
order of `Fin G.n`: after `i` rounds, a solution for `G[U ∩ {0,…,i-1}]`. -/
noncomputable def upTo (G : Graph) (U : Finset (Fin G.n)) (k : ℕ) :
    ℕ → Prog FVSOps (Option (Finset (Fin G.n)))
  | 0 => pure (some ∅)
  | i + 1 => do
      FreeM.lift (FVSOps.step G)
      let r ← upTo G U k i
      match r with
      | none => pure none
      | some S =>
        let A0 := S ∪ U.filter (fun v => v.val = i)
        if A0.card ≤ k then pure (some A0)
        else compress G (U.filter (fun v => v.val < i + 1)) A0 k
open Classical in
/-- The algorithm of `thm:fvs`: vertices with loops are forced into the
solution; all edges are subdivided, which makes the rest simple and keeps
the minimum solution size; then iterative compression. -/
noncomputable def fvs (G : Graph) (k : ℕ) : Prog FVSOps (Option (Finset (Fin G.n))) := do
  FreeM.lift (FVSOps.step G)
  let H := subdivide G
  let D0 := loopVerts G
  if k < D0.card then pure none
  else do
    let r ← upTo H (univ \ D0) (k - D0.card) H.n
    FreeM.lift (FVSOps.step H)
    match r with
    | none => pure none
    | some S => pure (some (project G (S ∪ D0)))
end FVSAlg
end SubexpDeletion
end

section -- From `SubexpDeletion/RingCSP.lean` (definitions used by ChallengeFVSPVC)
open Finset
namespace SubexpDeletion
namespace CNF
/-- Every clause has at most three literals. -/
def Width3 (φ : CNF) : Prop := ∀ c ∈ φ, c.length ≤ 3
end CNF
end SubexpDeletion
end

section -- From `SubexpDeletion/PVC.lean` (definitions used by ChallengeFVSPVC)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
namespace Graph
/-- `u` and `v` are distinct and joined by an edge. -/
def Adj (G : Graph) (u v : Fin G.n) : Prop := u ≠ v ∧ ∃ e, G.ends e = s(u, v)
/-- `S` meets every path `u – v – w` on three distinct vertices. -/
def IsP3Cover (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → u ∈ S ∨ v ∈ S ∨ w ∈ S
/-- `(G, k)` is a yes-instance of 3-Path Vertex Cover. -/
def PVCYes (G : Graph) (k : ℕ) : Prop := ∃ S, S.card ≤ k ∧ G.IsP3Cover S
end Graph
open Classical in
/-- The formula of `thm:pvc`: variable `v` for vertex `v` and a clause
`x_u ∨ x_v ∨ x_w` for every path `u – v – w` (no counter). -/
noncomputable def pvcCNF (G : Graph) : CNF :=
  ((univ : Finset (Fin G.n × Fin G.n × Fin G.n)).filter
      (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2)).toList.map
    (fun t => [⟨t.1.val, true⟩, ⟨t.2.1.val, true⟩, ⟨t.2.2.val, true⟩])
/-- The linear form `Σ_v x_v` on the vertex variables. -/
def sizeForm (n : ℕ) : List ℕ := List.replicate n 1
/-- Output of the Xiao–Kou kernel. -/
structure PKernel where
  G' : Graph
  k' : ℕ
/-- The queries available to the 3-Path VC algorithm. -/
inductive PVCOps : Type → Type where
  /-- Xiao–Kou: a kernel with at most `5k'` vertices, or `none` for NO. -/
  | kernel (G : Graph) (k : ℕ) : PVCOps (Option PKernel)
  /-- `thm:ringcsp`(a): all numbers `N_v` of the CNF `φ` on the variables
  `< N` and the linear forms `forms` (returned as the function `v ↦ N_v`). -/
  | count (N : ℕ) (φ : CNF) (forms : List (List ℕ)) : PVCOps (List ℕ → ℕ)
  /-- One round of our own polynomial-time work on (an instance built from) `G`. -/
  | step (G : Graph) : PVCOps Unit
/-- The exponent of `thm:ringcsp`(a): `x log log x / √(log x)`, shifted by 16 inside
the logarithms as for `gWW`. -/
noncomputable def satExp (x : ℝ) : ℝ :=
  x * Real.log (Real.log (x + 16)) / Real.sqrt (Real.log (x + 16))
/-- A model meets the cited specifications and charges our own steps
polynomially.
* Xiao–Kou kernel \cite{XiaoK23}: answers NO (`none`) only on NO-instances;
  otherwise an equivalent instance with `k' ≤ k` and at most `5k` vertices
  (weaker than the cited `5k'`, which is all the time bound needs),
  of polynomial size, at polynomial cost. (Stated for multigraphs: paths on
  three distinct vertices depend only on adjacency, so loops and parallel
  edges can be dropped first.)
* `thm:ringcsp`(a): for 3-CNFs on the variables `< N`, the answer is the
  function `v ↦ N_v`; for every fixed number `b` of forms the cost is
  `(|φ| + N W + N + 2)^{O(1)} · 2^{O(N log log N / √(log N))}` when every
  coefficient is at most `W`. -/
structure PVCAdmissible (M : Model PVCOps ℕ) : Prop where
  kernel_no : ∀ (G : Graph) (k : ℕ), M.evalQuery (PVCOps.kernel G k) = none → ¬ G.PVCYes k
  kernel_some : ∀ (G : Graph) (k : ℕ) (K : PKernel),
    M.evalQuery (PVCOps.kernel G k) = some K →
      K.k' ≤ k ∧ K.G'.n ≤ 5 * k ∧ (G.PVCYes k ↔ K.G'.PVCYes K.k')
  kernel_cost : ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
    (M.cost (PVCOps.kernel G k) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C ∧
      ∀ K, M.evalQuery (PVCOps.kernel G k) = some K →
        (K.G'.size : ℝ) ≤ ((G.size : ℝ) + 2) ^ C
  count_correct : ∀ (N : ℕ) (φ : CNF) (forms : List (List ℕ)), φ.Width3 → φ.VarsLt N →
    M.evalQuery (PVCOps.count N φ forms) = numV N ⟨φ, []⟩ forms
  count_cost : ∀ b : ℕ, ∃ C : ℕ, ∀ (N : ℕ) (φ : CNF) (forms : List (List ℕ)) (W : ℕ),
    φ.Width3 → φ.VarsLt N → forms.length ≤ b → (∀ a ∈ forms, a.length ≤ N) → CoeffLe forms W →
    (M.cost (PVCOps.count N φ forms) : ℝ) ≤
      ((φ.length : ℝ) + N * W + N + 2) ^ C * 2 ^ (C * satExp N)
  step_cost : ∃ C : ℕ, ∀ G : Graph, (M.cost (PVCOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C
/-- The algorithm of `thm:pvc` (decision version). -/
noncomputable def pvc (G : Graph) (k : ℕ) : Prog PVCOps Bool := do
  FreeM.lift (PVCOps.step G)
  let oK ← FreeM.lift (PVCOps.kernel G k)
  match oK with
  | none => pure false
  | some K => do
    FreeM.lift (PVCOps.step K.G')
    let f ← FreeM.lift (PVCOps.count K.G'.n (pvcCNF K.G') [sizeForm K.G'.n])
    pure (decide (∃ j ≤ K.k', 0 < f [j]))
end SubexpDeletion
end

section -- From `SubexpDeletion/PVCSearch.lean` (definitions used by ChallengeFVSPVC)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
namespace Graph
open Classical in
/-- Isolate the vertices of `D`: every edge with an end in `D` becomes a loop
at one of its ends. Same vertices and same number of edges as `G`. -/
noncomputable def isolate (G : Graph) (D : Finset (Fin G.n)) : Graph where
  n := G.n
  m := G.m
  ends e :=
    if ∃ v ∈ G.ends e, v ∈ D then s((G.ends e).out.1, (G.ends e).out.1) else G.ends e
end Graph
namespace PVCSearch
/-- Self-reduction over the vertices `vs`, with chosen set `D` and remaining
budget `b`: choose `v` iff `b > 0` and the decision algorithm `pvc` accepts
`(G.isolate (insert v D), b - 1)`. Returns the final chosen set. -/
noncomputable def selfReduce (G : Graph) :
    List (Fin G.n) → Finset (Fin G.n) → ℕ → Prog PVCOps (Finset (Fin G.n))
  | [], D, _ => pure D
  | v :: vs, D, b =>
    if b = 0 then pure D
    else do
      let ok ← pvc (G.isolate (insert v D)) (b - 1)
      if ok then selfReduce G vs (insert v D) (b - 1)
      else selfReduce G vs D b
end PVCSearch
/-- The algorithm of `thm:pvc`, search version: decide `(G, k)` with `pvc`;
on yes, find a solution by self-reduction. -/
noncomputable def pvcSearch (G : Graph) (k : ℕ) : Prog PVCOps (Option (Finset (Fin G.n))) := do
  let ok ← pvc G k
  if ok then do
    let S ← PVCSearch.selfReduce G (List.finRange G.n) ∅ k
    pure (some S)
  else pure none
end SubexpDeletion
end

section -- From `SubexpDeletion/RPVC.lean` (definitions used by ChallengeFVSPVC)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
namespace Graph
/-- `p` is a path on `r` vertices: `r` distinct vertices, consecutive ones
adjacent. (Every path is listed twice, once per direction.) -/
def IsRPath (G : Graph) (r : ℕ) (p : Fin r → Fin G.n) : Prop :=
  Function.Injective p ∧ ∀ (i : ℕ) (h : i + 1 < r), G.Adj (p ⟨i, Nat.lt_of_succ_lt h⟩) (p ⟨i + 1, h⟩)
/-- `S` meets every path on `r` vertices. -/
def IsRPathCover (G : Graph) (r : ℕ) (S : Finset (Fin G.n)) : Prop :=
  ∀ p : Fin r → Fin G.n, G.IsRPath r p → ∃ i, p i ∈ S
/-- `(G, k)` is a yes-instance of `r`-Path Vertex Cover. -/
def RPVCYes (G : Graph) (r k : ℕ) : Prop := ∃ S, S.card ≤ k ∧ G.IsRPathCover r S
open Classical in
/-- The hypergraph of `cor:rpvc`: the vertex sets of the paths on `r` vertices. -/
noncomputable def rpathFamily (G : Graph) (r : ℕ) : List (Finset (Fin G.n)) :=
  ((univ : Finset (Fin r → Fin G.n)).filter (G.IsRPath r)).toList.map
    (fun p => univ.image p)
end Graph
/-- `X ⊆ {0, …, N-1}` with `|X| ≤ k` meets every set of `F`. -/
def HSYes (N : ℕ) (F : List (Finset (Fin N))) (k : ℕ) : Prop :=
  ∃ X : Finset (Fin N), X.card ≤ k ∧ ∀ s ∈ F, (X ∩ s).Nonempty
/-- The exponent `k λ(k) log log k` of the `d`-Hitting Set algorithm of
Kundu et al., with the conventions of `satExp` (shift 16 inside the
logarithms). -/
noncomputable def hsExp (x : ℝ) : ℝ := satExp x * Real.log (Real.log (x + 16))
/-- The queries available to the `r`-Path VC algorithm. -/
inductive RPVCOps : Type → Type where
  /-- Kundu et al.: does the family `F` of sets of size `≤ d` over `Fin N`
  have a hitting set of size at most `k`? -/
  | hs (d N : ℕ) (F : List (Finset (Fin N))) (k : ℕ) : RPVCOps Bool
  /-- One round of our own polynomial-time work on (an instance built from) `G`. -/
  | step (G : Graph) : RPVCOps Unit
/-- A model meets the cited specification and charges our own steps
polynomially.
* `d`-Hitting Set \cite{Kundu2026aftereth}, as the paper uses it: for every
  `d`, on families of sets of size at most `d`, the answer is correct, at
  cost `(N + |F| + 2)^{C_d} · 2^{C_d · k λ(k) log log k}` with `C_d`
  depending on `d` only. (The input length is `O(d (N + |F|))`; the
  parameter `k` enters only the exponential factor.) -/
structure RPVCAdmissible (M : Model RPVCOps ℕ) : Prop where
  hs_correct : ∀ (d N : ℕ) (F : List (Finset (Fin N))) (k : ℕ), (∀ s ∈ F, s.card ≤ d) →
    (M.evalQuery (RPVCOps.hs d N F k) = true ↔ HSYes N F k)
  hs_cost : ∀ d : ℕ, ∃ C : ℕ, ∀ (N : ℕ) (F : List (Finset (Fin N))) (k : ℕ),
    (∀ s ∈ F, s.card ≤ d) →
      (M.cost (RPVCOps.hs d N F k) : ℝ) ≤ ((N : ℝ) + F.length + 2) ^ C * 2 ^ (C * hsExp k)
  step_cost : ∃ C : ℕ, ∀ G : Graph, (M.cost (RPVCOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C
namespace RPVCAlg
/-- One `step G` per element of the list. -/
noncomputable def stepEach (G : Graph) {α : Type} : List α → Prog RPVCOps Unit
  | [] => pure ()
  | _ :: xs => do
    FreeM.lift (RPVCOps.step G)
    stepEach G xs
end RPVCAlg
/-- The algorithm of `cor:rpvc`: build the hypergraph of `r`-paths (one step
per candidate sequence `Fin r → Fin G.n`), then ask `r`-Hitting Set. -/
noncomputable def rpvc (r : ℕ) (G : Graph) (k : ℕ) : Prog RPVCOps Bool := do
  FreeM.lift (RPVCOps.step G)
  RPVCAlg.stepEach G (univ : Finset (Fin r → Fin G.n)).toList
  FreeM.lift (RPVCOps.hs r G.n (G.rpathFamily r) k)
end SubexpDeletion
end

/-! ## The compared theorems -/

namespace SubexpDeletion.Main

open Finset Algolean.Algorithms Cslib

/-- `thm:fvs` (deterministic Feedback Vertex Set). Fix any query model `M` that
satisfies the cited results (`Admissible`: the kernel of Cao, Chen and Liu and
the algorithm of Wu and Wang, at their cited costs). There is a constant `C`
such that for every multigraph `G` and every `k`, the deterministic algorithm
`FVSAlg.fvs` outputs a feedback vertex set of size at most `k` if one exists
and `none` otherwise, in time at most `2^k · 2^{C · gWW k} (|G| + 2)^C`. -/
theorem fvs_correct_and_time (M : Model FVSOps ℕ) (hM : Admissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (∀ S : Finset (Fin G.n), (FVSAlg.fvs G k).eval M = some S → S.card ≤ k ∧ G.IsFVS S) ∧
      ((FVSAlg.fvs G k).eval M = none → ¬ ∃ S : Finset (Fin G.n), S.card ≤ k ∧ G.IsFVS S) ∧
      (((FVSAlg.fvs G k).time M : ℕ) : ℝ) ≤
        2 ^ k * 2 ^ (C * gWW k) * ((G.size : ℝ) + 2) ^ C := by
  sorry

/-- The hypotheses of `fvs_correct_and_time` can be met. -/
theorem admissible_exists : ∃ M : Model FVSOps ℕ, Admissible M := by
  sorry

/-- `thm:pvc` (3-Path Vertex Cover, decision). Fix any query model `M` that
satisfies the cited results (`PVCAdmissible`: the 5k kernel of Xiao and Kou
and the Ring CSP counting algorithm). There is a constant `C` such that for
every graph `G` and every `k`, the algorithm `pvc` decides whether `G` has a
3-path vertex cover of size at most `k`, in time `2^{C · satExp k} (|G| + 2)^C`. -/
theorem pvc_correct_and_time (M : Model PVCOps ℕ) (hM : PVCAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      ((pvc G k).eval M = true ↔ G.PVCYes k) ∧
      (((pvc G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by
  sorry

/-- `thm:pvc` with the search version: `pvcSearch` outputs a 3-path vertex
cover of size at most `k` if one exists and `none` otherwise, within the same
time bound. -/
theorem pvcSearch_correct_and_time (M : Model PVCOps ℕ) (hM : PVCAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (∀ S : Finset (Fin G.n), (pvcSearch G k).eval M = some S → S.card ≤ k ∧ G.IsP3Cover S) ∧
      ((pvcSearch G k).eval M = none → ¬ G.PVCYes k) ∧
      (((pvcSearch G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by
  sorry

/-- The hypotheses of `pvc_correct_and_time` can be met. -/
theorem pvcAdmissible_exists : ∃ M : Model PVCOps ℕ, PVCAdmissible M := by
  sorry

/-- `cor:rpvc` (r-Path Vertex Cover). Fix any query model `M` that satisfies the
cited result (`RPVCAdmissible`: the deterministic d-Hitting Set algorithm of
Kundu et al.). For every `r` there is a constant `C` such that the algorithm
`rpvc r` decides whether a graph `G` has an `r`-path vertex cover of size at
most `k`, in time `2^{C · hsExp k} (|G| + 2)^C`. -/
theorem rpvc_correct_and_time (M : Model RPVCOps ℕ) (hM : RPVCAdmissible M) (r : ℕ) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      ((rpvc r G k).eval M = true ↔ G.RPVCYes r k) ∧
      (((rpvc r G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * hsExp k) * ((G.size : ℝ) + 2) ^ C := by
  sorry

/-- The hypotheses of `rpvc_correct_and_time` can be met. -/
theorem rpvcAdmissible_exists : ∃ M : Model RPVCOps ℕ, RPVCAdmissible M := by
  sorry

end SubexpDeletion.Main
