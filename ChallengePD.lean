module

public import Mathlib
public import Cslib

@[expose] public section

/-!
# Pseudoforest Deletion in time `2^{O(k/(log k)^{1/38})} n^{O(1)}`: statements

`SubexpDeletion.Main.pd_correct_and_time`: for every query model satisfying the cited results
(`CoreAdmissible`: the Ring CSP counting algorithm and the sparsification theorem of Kundu,
Panolan, Saurabh, Xue and Zehavi, at their cited costs, and a polynomial `step`), the randomized
algorithm `pd` never outputs a wrong answer, succeeds on a YES instance with probability at least
`2/3`, and runs in time `2^{C k / s(k)^{1/19}} (|G| + 2)^C` with `s(k) = √(log₂(k + 2))`.
`coreAdmissible_exists` shows that the hypotheses can be met.

Running time is measured in Algolean's query model (`Prog`, `Model`, `Prog.time`, repeated below):
queries have declared costs, pure Lean code is free, and polynomial bookkeeping is charged as
`step` queries. Randomness is a finite random tape (`Tape`, `withTape`, `tapeProb`).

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

section -- From `SubexpDeletion/Basic.lean` (definitions used by ChallengePD and ChallengeAFD)
open Finset
namespace SubexpDeletion
namespace MGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)
open Classical in
/-- The edges with one end in `X` and the other in `Y`
(for disjoint `X`, `Y` this is the multiset `E(X, Y)` of the paper). -/
noncomputable def edgesBetween (X Y : Finset V) : Finset E :=
  univ.filter (fun e => ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(x, y))
open Classical in
/-- `c(G[X])`, the number of connected components of `G[X]`. -/
noncomputable def numComp (X : Finset V) : ℕ :=
  (X.image (G.adjGraph X).connectedComponentMk).card
/-- The excess `ex(G[X]) = |E(G[X])| - |V(G[X])| + c(G[X])`. -/
noncomputable def excess (X : Finset V) : ℤ :=
  ((G.edgesIn X).card : ℤ) - X.card + G.numComp X
end MGraph
end SubexpDeletion
end

section -- From `SubexpDeletion/RingCSP.lean` (definitions used by ChallengePD and ChallengeAFD)
open Finset
namespace SubexpDeletion
namespace Lit
/-- The negated literal. -/
def neg (l : Lit) : Lit := ⟨l.var, !l.pos⟩
end Lit
namespace Constraints
/-- Every variable of `Γ` is below `N`. -/
def VarsLt (N : ℕ) (Γ : Constraints) : Prop :=
  Γ.cls.VarsLt N ∧ ∀ a ∈ Γ.amo, ∀ l ∈ a, l.var < N
/-- The number of literal occurrences of `Γ`. -/
def occ (Γ : Constraints) : ℕ :=
  (Γ.cls.map List.length).sum + (Γ.amo.map List.length).sum
/-- `Γ` with the unit clauses `[l]` for `l ∈ ls` added. -/
def addUnits (Γ : Constraints) (ls : List Lit) : Constraints :=
  ⟨Γ.cls ++ ls.map (fun l => [l]), Γ.amo⟩
/-- Pad `Γ` (variables `< N`) to `N + d` variables: unit clauses `¬x` on
the new variables. -/
def pad (N d : ℕ) (Γ : Constraints) : Constraints :=
  Γ.addUnits ((List.range d).map (fun i => (⟨N + i, false⟩ : Lit)))
end Constraints
end SubexpDeletion
end

section -- From `SubexpDeletion/Marking.lean` (definitions used by ChallengePD and ChallengeAFD)
open Finset
namespace SubexpDeletion
namespace MGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)
/-- `att(X) = |E_H(X, A)|`. -/
noncomputable def att (A X : Finset V) : ℕ := (G.edgesBetween X A).card
end MGraph
end SubexpDeletion
end

section -- From `SubexpDeletion/Shortening.lean` (definitions used by ChallengePD and ChallengeAFD)
open Finset
namespace SubexpDeletion
/-- A shortening state: current ends of every edge, live vertices and live
edges (see the module docstring). -/
structure ShortState (V E : Type*) where
  ends : E → Sym2 V
  verts : Finset V
  edges : Finset E
namespace ShortState
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
/-- The multigraph of live edges. The graph of the state is
`s.toM[s.verts]`. -/
def toM (s : ShortState V E) : MGraph V {e // e ∈ s.edges} := ⟨fun e => s.ends e.1⟩
open Classical in
/-- The degree of `v`: live edges at `v`, a loop counted twice. -/
noncomputable def deg (s : ShortState V E) (v : V) : ℕ :=
  ∑ e ∈ s.edges, if s.ends e = s(v, v) then 2 else if v ∈ s.ends e then 1 else 0
/-- `v` has a loop. -/
def HasLoop (s : ShortState V E) (v : V) : Prop := ∃ e ∈ s.edges, s.ends e = s(v, v)
/-- Some live edge has ends `u` and `w`. -/
def Adj (s : ShortState V E) (u w : V) : Prop := ∃ e ∈ s.edges, s.ends e = s(u, w)
open Classical in
/-- Delete the vertex set `D` and every live edge with an end in `D`. -/
noncomputable def delVerts (s : ShortState V E) (D : Finset V) : ShortState V E where
  ends := s.ends
  verts := s.verts \ D
  edges := s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∉ D)
/-- Contract the edge `e` with ends `u, v`, keeping the name `u`: `v` and `e`
are removed and every end at `v` becomes `u`. -/
def contract (s : ShortState V E) (u v : V) (e : E) : ShortState V E where
  ends := fun e' => Sym2.map (fun x => if x = v then u else x) (s.ends e')
  verts := s.verts.erase v
  edges := s.edges.erase e
/-- The outside component of `s` containing `v`: the component of
`s - B` containing `v`. -/
noncomputable def outComp (s : ShortState V E) (B : Finset V) (v : V) : Finset V :=
  s.toM.compVerts (s.verts \ B) v
/-- One application of a shortening rule with respect to `B`.
* (R1) delete a vertex `v ∉ B` of degree at most one;
* (R2) delete an outside component without attachment edges;
* (R3) if `u ≠ v` lie outside `B`, have degree exactly two, have no loops
  and no neighbours in `B`, and are joined by exactly one edge `e`,
  contract `e` (keeping the name `u`). -/
inductive ShortStep (B : Finset V) : ShortState V E → ShortState V E → Prop
  | r1 (s : ShortState V E) (v : V) (hv : v ∈ s.verts) (hvB : v ∉ B) (hdeg : s.deg v ≤ 1) :
      ShortStep B s (s.delVerts {v})
  | r2 (s : ShortState V E) (v : V) (hv : v ∈ s.verts \ B)
      (hatt : s.toM.edgesBetween (s.outComp B v) B = ∅) :
      ShortStep B s (s.delVerts (s.outComp B v))
  | r3 (s : ShortState V E) (u v : V) (e : E) (hu : u ∈ s.verts \ B) (hv : v ∈ s.verts \ B)
      (huv : u ≠ v) (hdu : s.deg u = 2) (hdv : s.deg v = 2)
      (hlu : ¬ s.HasLoop u) (hlv : ¬ s.HasLoop v)
      (hnu : ∀ b ∈ B, ¬ s.Adj u b) (hnv : ∀ b ∈ B, ¬ s.Adj v b)
      (he : e ∈ s.edges) (hends : s.ends e = s(u, v))
      (huniq : ∀ e' ∈ s.edges, s.ends e' = s(u, v) → e' = e) :
      ShortStep B s (s.contract u v e)
/-- No shortening rule applies. -/
def Reduced (B : Finset V) (s : ShortState V E) : Prop := ∀ t, ¬ ShortStep B s t
section OfSet
variable {E' : Type*} [Fintype E'] (G : MGraph V E') (U : Finset V)
/-- The state of `H = G[U]`: the ends of `G`, live vertices `U` and live
edges `E(G[U])`. -/
noncomputable def ofSet : ShortState V E' :=
  ⟨G.ends, U, G.edgesIn U⟩
variable [DecidableEq E']
end OfSet
end ShortState
end SubexpDeletion
end

section -- From `SubexpDeletion/Family.lean` (definitions used by ChallengePD and ChallengeAFD)
open Finset
namespace SubexpDeletion
/-- The symbols of the family: `x v` for a vertex of `B`, the flag `z T` for
an outside component with vertex set `T`, and the flag `a e` for a core
edge. -/
inductive FSym (V E : Type*) where
  | x (v : V)
  | z (T : Finset V)
  | a (e : E)
  deriving DecidableEq
/-- Whether a symbol is a flag (`z T` or `a e`). -/
def FSym.isFlag {V E : Type*} : FSym V E → Bool
  | .x _ => false
  | .z _ => true
  | .a _ => true
namespace MGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : MGraph V E)
/-- The vertex sets of the components of `G[U \ B]` (outside components). -/
noncomputable def outComps (U B : Finset V) : Finset (Finset V) :=
  (U \ B).image (fun v => G.compVerts (U \ B) v)
/-- `mult(u, T) = |E_G({u}, T)|`. -/
noncomputable def mult (u : V) (T : Finset V) : ℕ := (G.edgesBetween {u} T).card
open Classical in
/-- `N_B(T) = {u ∈ B : mult(u, T) ≥ 1}`. -/
noncomputable def NB (B T : Finset V) : Finset V := B.filter (fun u => 1 ≤ G.mult u T)
open Classical in
/-- The family `F(G, B)`, the union of the sets of types (C1), (C2), (C3). -/
noncomputable def family (U B : Finset V) : Finset (Finset (FSym V E)) :=
  ((G.outComps U B).biUnion fun T =>
      ((G.NB B T ×ˢ G.NB B T).filter (fun p => p.1 ≠ p.2)).image
        (fun p => ({FSym.x p.1, FSym.x p.2, FSym.z T} : Finset (FSym V E)))) ∪
  ((G.outComps U B).biUnion fun T =>
      ((G.NB B T).filter (fun u => 2 ≤ G.mult u T ∨ 1 ≤ G.excess T)).image
        (fun u => ({FSym.x u, FSym.z T} : Finset (FSym V E)))) ∪
  ((G.edgesIn B).image fun e =>
      insert (FSym.a e) ((B.filter (fun v => v ∈ G.ends e)).image FSym.x))
section Kept
variable (U B : Finset V) (F' : Finset (Finset (FSym V E)))
open Classical in
/-- The outside components whose flag occurs in `F'`. -/
noncomputable def keptComps : Finset (Finset V) :=
  (G.outComps U B).filter (fun T => ∃ A ∈ F', FSym.z T ∈ A)
open Classical in
/-- The core edges whose flag occurs in `F'`. -/
noncomputable def keptCore : Finset E :=
  (G.edgesIn B).filter (fun e => ∃ A ∈ F', FSym.a e ∈ A)
/-- `V(G')`: `B` and the kept outside components. -/
noncomputable def vertsG' : Finset V := B ∪ (G.keptComps U B F').biUnion id
/-- `E(G')`: the kept core edges, and the edges and attachment edges of the
kept outside components. -/
noncomputable def edgesG' : Finset E :=
  G.keptCore B F' ∪ (G.keptComps U B F').biUnion (fun T => G.edgesIn T ∪ G.edgesBetween T B)
/-- The multigraph `G'` (with edge type `E(G')`); the graph is
`G' F'[vertsG' F']`. -/
def G' : MGraph V {e // e ∈ G.edgesG' U B F'} := ⟨fun e => G.ends e.1⟩
open Classical in
/-- `Q'`: the sets of `F'` without a flag, read as sets of vertices of `B`.
(It does not depend on `G`, so it is written `Qp B F'`.) -/
noncomputable def Qp : Finset (Finset V) :=
  (F'.filter (fun A => ∀ y ∈ A, y.isFlag = false)).image
    (fun A => B.filter (fun v => FSym.x v ∈ A))
end Kept
end MGraph
end SubexpDeletion
end

section -- From `SubexpDeletion/Randomized.lean` (definitions used by ChallengePD and ChallengeAFD)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
universe v
/-- The queries `Q` together with the random draw `sample p n`, a uniform
element of `Fin (n + 1)` read at address `p`. -/
inductive WithCoins (Q : Type → Type v) : Type → Type (max 1 v) where
  | det {ι : Type} (q : Q ι) : WithCoins Q ι
  | sample (p n : ℕ) : WithCoins Q (Fin (n + 1))
/-- A random tape: an element of `Fin (n + 1)` for every address `p < T` and
range `n < T`. Uniform on this finite type means independent uniform cells. -/
abbrev Tape (T : ℕ) : Type := (p : Fin T) → (n : Fin T) → Fin (n.val + 1)
/-- The answer of the tape to `sample p n`; `0` outside the tape. -/
def readTape {T : ℕ} (ρ : Tape T) (p n : ℕ) : Fin (n + 1) :=
  if h : p < T ∧ n < T then ρ ⟨p, h.1⟩ ⟨n, h.2⟩ else 0
/-- The model answering deterministic queries by `M` and draws from the tape
`ρ`. A draw from `Fin (n + 1)` costs `n + 1`. -/
def withTape {Q : Type → Type v} (M : Model Q ℕ) {T : ℕ} (ρ : Tape T) :
    Model (WithCoins Q) ℕ where
  evalQuery := fun q => match q with
    | .det q => M.evalQuery q
    | .sample p n => readTape ρ p n
  cost := fun q => match q with
    | .det q => M.cost q
    | .sample _ n => n + 1
open Classical in
/-- The fraction of tapes of length `T` with property `P`. -/
noncomputable def tapeProb (T : ℕ) (P : Tape T → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / (Fintype.card (Tape T) : ℝ)
/-- An address: an injective code of a list of natural numbers. -/
def addr (l : List ℕ) : ℕ := l.foldr (fun a acc => Nat.pair a acc + 1) 0
/-- A deterministic query, as a program. -/
abbrev detQ {Q : Type → Type v} {ι : Type} (q : Q ι) : Prog (WithCoins Q) ι :=
  FreeM.lift (WithCoins.det q)
/-- A uniform draw from `Fin (n + 1)` at address `p`. -/
abbrev draw {Q : Type → Type v} (p n : ℕ) : Prog (WithCoins Q) (Fin (n + 1)) :=
  FreeM.lift (WithCoins.sample p n)
/-- Run `f` on the elements of `l` in order and return the first `some`. -/
def firstSome {Q : Type → Type v} {α β : Type} (l : List β)
    (f : β → Prog Q (Option α)) : Prog Q (Option α) :=
  match l with
  | [] => pure none
  | b :: bs => do
      let r ← f b
      match r with
      | some a => pure (some a)
      | none => firstSome bs f
/-- The queries of the Pseudoforest Deletion and Almost Forest Deletion
algorithms. -/
inductive DelOps : Type → Type 1 where
  /-- `thm:ringcsp`(b): all numbers `N_v(Γ)` of the clauses and
  at-most-one constraints `Γ` on the variables `< N` and the linear forms
  `forms`, returned as the function `v ↦ N_v(Γ)`. -/
  | count (N : ℕ) (Γ : Constraints) (forms : List (List ℕ)) : DelOps (List ℕ → ℕ)
  /-- `thm:sparsify` with `ε = 2^{-j}`: the families `𝓕₁, 𝓕₂, …`. -/
  | sparsify {σ : Type} (F : Finset (Finset σ)) (h j : ℕ) : DelOps (List (Finset (Finset σ)))
  /-- Bafna–Berman–Fujito: a feedback vertex set of the simple graph `G[U]`
  of size at most twice the minimum. -/
  | approx (G : Graph) (U : Finset (Fin G.n)) : DelOps (Finset (Fin G.n))
  /-- One round of our own polynomial-time work on (an instance built from) `G`. -/
  | step (G : Graph) : DelOps Unit
/-- `s(x) = √(log₂(x + 2))`, as in the paper. -/
noncomputable def sfun (x : ℝ) : ℝ := Real.sqrt (Real.logb 2 (x + 2))
/-- `X` meets every set of `𝓕` (for any ground type). -/
def HitsAll {σ : Type} (X : Finset σ) (F : Finset (Finset σ)) : Prop :=
  ∀ A ∈ F, ∃ y ∈ A, y ∈ X
open Classical in
/-- The output specification of `thm:sparsify` with `ε = 2^{-j}`: at most
`2^{εh}` families, and (S1) sets of size at most three, every element in at
most `(6/ε)^8 = 6^8 2^{8j}` sets; (S2) every `X` with `|X| ≤ h` hitting
`F` hits some `Fᵢ`; (S3) every `X` hitting some `Fᵢ` hits `F`; (S4) every set
of every `Fᵢ` is a subset of a set of `F`. -/
def SparsifyOut {σ : Type} (F : Finset (Finset σ)) (h j : ℕ)
    (Fs : List (Finset (Finset σ))) : Prop :=
  (Fs.length : ℝ) ≤ (2 : ℝ) ^ ((h : ℝ) / 2 ^ j) ∧
  (∀ F' ∈ Fs, (∀ A ∈ F', A.card ≤ 3) ∧
    ∀ x : σ, (F'.filter (fun A => x ∈ A)).card ≤ 6 ^ 8 * 2 ^ (8 * j)) ∧
  (∀ X : Finset σ, X.card ≤ h → HitsAll X F → ∃ F' ∈ Fs, HitsAll X F') ∧
  (∀ F' ∈ Fs, ∀ X : Finset σ, HitsAll X F' → HitsAll X F) ∧
  (∀ F' ∈ Fs, ∀ A ∈ F', ∃ A₀ ∈ F, A ⊆ A₀)
open Classical in
/-- The specifications used by `thm:pd`.
* `thm:ringcsp`(b): on clauses and at-most-one constraints with variables
  `< N`, the answer is `v ↦ N_v(Γ)`; for every number `b` of forms and every
  density `A` there is `C` such that, with at most `A·N + A` literal
  occurrences, at most `A·N + A` constraints, coefficient lists of length
  at most `N` and coefficients at most `W`, the cost is at most
  `((N+2)(W+1))^C · 2^{C N / s(N)}` (for `N ≥ 1`, `A·N + A ≤ 2A·N`, so this
  is the cited bound with the constant `2A`; the bounds on the number of
  constraints and on the lengths of the coefficient lists make the input
  size polynomial in `N`, as in the cited setting).
* `thm:sparsify` (Kundu et al.): for `j ≥ 2` and a family of sets of size at
  most three, the output meets `SparsifyOut`; the cost is at most
  `2^{h/2^j} (|F| + |⋃F| + h + j + 2)^C` with `C` independent of `j`
  (`h` in place of the cited `log h` only weakens the hypothesis).
* `step` costs a polynomial in `|I|`. -/
structure CoreAdmissible (M : Model DelOps ℕ) : Prop where
  count_correct : ∀ (N : ℕ) (Γ : Constraints) (forms : List (List ℕ)), Γ.VarsLt N →
    M.evalQuery (DelOps.count N Γ forms) = numV N Γ forms
  count_cost : ∀ b A : ℕ, ∃ C : ℕ, ∀ (N : ℕ) (Γ : Constraints) (forms : List (List ℕ)) (W : ℕ),
    Γ.VarsLt N → Γ.occ ≤ A * N + A → Γ.cls.length + Γ.amo.length ≤ A * N + A →
    forms.length ≤ b → (∀ a ∈ forms, a.length ≤ N) → CoeffLe forms W →
    (M.cost (DelOps.count N Γ forms) : ℝ) ≤
      (((N : ℝ) + 2) * ((W : ℝ) + 1)) ^ C * (2 : ℝ) ^ ((C : ℝ) * N / sfun N)
  sparsify_spec : ∀ (σ : Type) (F : Finset (Finset σ)) (h j : ℕ), 2 ≤ j →
    (∀ A ∈ F, A.card ≤ 3) → SparsifyOut F h j (M.evalQuery (DelOps.sparsify F h j))
  sparsify_cost : ∃ C : ℕ, ∀ (σ : Type) (F : Finset (Finset σ)) (h j : ℕ),
    (∀ A ∈ F, A.card ≤ 3) →
    (M.cost (DelOps.sparsify F h j) : ℝ) ≤
      (2 : ℝ) ^ ((h : ℝ) / 2 ^ j) * ((F.card : ℝ) + (F.biUnion id).card + h + j + 2) ^ C
  step_cost : ∃ C : ℕ, ∀ G : Graph, (M.cost (DelOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C
open Classical in
/-- The graph `G[X]` as a `Graph` with vertices `Fin |X|` and edges
`Fin |E(G[X])|`, numbered by `Finset.equivFin`. -/
noncomputable def MGraph.toGraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MGraph V E) (X : Finset V) : Graph where
  n := X.card
  m := (G.edgesIn X).card
  ends i :=
    let e := (G.edgesIn X).equivFin.symm i
    let p := (G.ends e.1).out
    s(X.equivFin ⟨p.1, (Finset.mem_filter.1 e.2).2 p.1 (Sym2.out_fst_mem _)⟩,
      X.equivFin ⟨p.2, (Finset.mem_filter.1 e.2).2 p.2 (Sym2.out_snd_mem _)⟩)
/-- A vertex set `Y` of `V`, read as a vertex set of `G[X]` renumbered. -/
noncomputable def toLocal {V : Type} [DecidableEq V] (X Y : Finset V) : Finset (Fin X.card) :=
  (X.attach.filter (fun v => v.1 ∈ Y)).image X.equivFin
/-- A vertex set of `G[X]` renumbered, read back as a vertex set of `V`. -/
noncomputable def fromLocal {V : Type} [DecidableEq V] (X : Finset V)
    (S : Finset (Fin X.card)) : Finset V :=
  S.image (fun i => (X.equivFin.symm i).1)
/-- Self-reduction with `thm:ringcsp`: fix the literals `xs` one at a time by
unit clauses, keeping the restriction whose numbers `v ↦ N_v` pass the test
`good` (one `count` query per literal); returns the fixed literals. -/
noncomputable def countReduce (N : ℕ) (Γ : Constraints) (forms : List (List ℕ))
    (good : (List ℕ → ℕ) → Bool) : List Lit → Prog (WithCoins DelOps) (List Lit)
  | [] => pure []
  | x :: xs => do
      let f ← detQ (DelOps.count N (Γ.addUnits [x]) forms)
      if good f then do
        let r ← countReduce N (Γ.addUnits [x]) forms good xs
        pure (x :: r)
      else do
        let r ← countReduce N (Γ.addUnits [x.neg]) forms good xs
        pure (x.neg :: r)
/-- An output of `lem:marking`: witnesses `W₁, …, W_m` and the set `Z`. -/
structure MarkOut (n : ℕ) where
  m : ℕ
  W : Fin m → Finset (Fin n)
  Z : Finset (Fin n)
instance (n : ℕ) : Nonempty (MarkOut n) := ⟨⟨0, Fin.elim0, ∅⟩⟩
/-- `lem:marking` (i)–(iii) for `F = G[X]` and attachments to `A`
(`att(Y) = |E_G(Y, A)|`), with `Π_r`: the witnesses are pairwise disjoint
non-empty connected subsets of `X` with `att ≥ q`, `Z ⊆ X`, `|Z| ≤ 2m`, and
every component `T` of `G[X \ Z]` has `att(T) ≤ (r+1)(q-1)` and
`|E(T, Z)| ≤ 2r + 2`. -/
def MarkValid (G : Graph) (X A : Finset (Fin G.n)) (r q : ℕ) (o : MarkOut G.n) : Prop :=
  (∀ i, o.W i ⊆ X) ∧ (∀ i i', i ≠ i' → Disjoint (o.W i) (o.W i')) ∧ o.Z ⊆ X ∧
  (∀ i, (o.W i).Nonempty ∧
    (∀ u ∈ o.W i, ∀ w ∈ o.W i, (G.toM.adjGraph (o.W i)).Reachable u w) ∧
    q ≤ G.toM.att A (o.W i)) ∧
  o.Z.card ≤ 2 * o.m ∧
  ∀ w ∈ X \ o.Z,
    G.toM.att A (G.toM.compVerts (X \ o.Z) w) ≤ (r + 1) * (q - 1) ∧
    (G.toM.edgesBetween (G.toM.compVerts (X \ o.Z) w) o.Z).card ≤ 2 * r + 2
/-- Some output of `lem:marking` (one exists when `G[X] ∈ Π_r`, by
`MGraph.marking`); its polynomial-time computation is charged as `step`. -/
noncomputable def markOf (G : Graph) (X A : Finset (Fin G.n)) (r q : ℕ) : MarkOut G.n :=
  Classical.epsilon (MarkValid G X A r q)
/-- Some state obtained from `s` by applying (R1)–(R3) exhaustively (one
exists by `ShortState.exists_reduced`); charged as `step`. -/
noncomputable def shortenOf {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (B : Finset V) (s : ShortState V E) : ShortState V E :=
  @Classical.epsilon _ ⟨s⟩
    (fun t => Relation.ReflTransGen (ShortState.ShortStep B) s t ∧ ShortState.Reduced B t)
/-- The result of a structural trial: a solution `D`, a tuple `(D, B)` (the
graph is `H = G[U \ D]` and the budget `k - |D|`), or failure. -/
inductive TrialRes (n : ℕ) where
  | sol (D : Finset (Fin n))
  | tuple (D B : Finset (Fin n))
  | fail
open Classical in
/-- The loop of the structural trial on `G[U]` with modulator `A₀`
(`F = G[U \ A₀] ∈ Π_r` fixed), budget `k`, threshold `q (k + |A_D| + e)` and
stopping test `stop`. With `D` the vertices moved so far, `A_D = A₀ \ D`:
1. if `k - |D| = 0`, return `D` if `stop D` and fail otherwise;
2. take a marking of `(G[U \ D], A_D)`;
3. if `m > q (k + |A_D| + e)`, draw a witness `i` and then one of its
   attachment edges uniformly (addresses `pre ++ [|D|, 0]` and
   `pre ++ [|D|, 1]`), add its end in `A_D` to `D` and repeat;
4. otherwise return `(D, A_D ∪ Z)`.
`fuel` bounds the number of rounds (`k + 2` suffices). -/
noncomputable def trialLoop (G : Graph) (U A0 : Finset (Fin G.n)) (k q r e : ℕ)
    (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) :
    ℕ → Finset (Fin G.n) → Prog (WithCoins DelOps) (TrialRes G.n)
  | 0, _ => pure .fail
  | fuel + 1, D => do
      detQ (DelOps.step G)
      if k - D.card = 0 then
        pure (if stop D then .sol D else .fail)
      else
        let A := A0 \ D
        let o := markOf G (U \ A0) A r q
        if q * (k + A.card + e) < o.m then do
          let i ← draw (Q := DelOps) (addr (pre ++ [D.card, 0])) (o.m - 1)
          let W := (List.ofFn o.W).getD i.val ∅
          let L := (G.toM.edgesBetween W A).toList
          let j ← draw (Q := DelOps) (addr (pre ++ [D.card, 1])) (L.length - 1)
          match L[j.val]? with
          | none => pure .fail
          | some ed =>
            let p := (G.ends ed).out
            let y := if p.1 ∈ A then p.1 else p.2
            trialLoop G U A0 k q r e stop pre fuel (insert y D)
        else pure (.tuple D (A ∪ o.Z))
/-- The structural trial (`prop:pd-trial`; with `r = 0`, `e = ℓ` and the
excess test in `sec:afd`). -/
noncomputable def structTrial (G : Graph) (U A0 : Finset (Fin G.n)) (k q r e : ℕ)
    (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) : Prog (WithCoins DelOps) (TrialRes G.n) :=
  trialLoop G U A0 k q r e stop pre (k + 2) ∅
/-- The largest `i ≥ 5` with `P i` among `i ≤ bound`, or `5`: so `2^i` is the
largest power of two `q ≥ 32` with `P (log₂ q)`, or `q = 32`. -/
noncomputable def logQ (P : ℕ → Prop) (bound : ℕ) : ℕ := by
  classical exact max 5 (Nat.findGreatest (fun i => 5 ≤ i ∧ P i) bound)
end SubexpDeletion
end

section -- From `SubexpDeletion/PdCNF.lean` (definitions used by ChallengePD)
open Finset
namespace SubexpDeletion
namespace Graph
/-- `d_v`, the vertex variable. -/
def dLit (J : Graph) (v : Fin J.n) : Lit := ⟨v.val, true⟩
/-- `t_{e,a}` for the first end `a` of `Quot.out (J.ends e)`. -/
def tALit (J : Graph) (e : Fin J.m) : Lit := ⟨J.n + 3 * e.val, true⟩
/-- `t_{e,b}` for the second end `b` of `Quot.out (J.ends e)`. -/
def tBLit (J : Graph) (e : Fin J.m) : Lit := ⟨J.n + 3 * e.val + 1, true⟩
/-- `z_e`. -/
def zLit (J : Graph) (e : Fin J.m) : Lit := ⟨J.n + 3 * e.val + 2, true⟩
open Classical in
/-- The out-literals of `v`: `t_{e,v}` for each non-loop edge `e` at `v`, and
one `¬d_v` for each loop at `v`. -/
noncomputable def outLits (J : Graph) (v : Fin J.n) : List Lit :=
  (List.finRange J.m).flatMap (fun e =>
    let p := Quot.out (J.ends e)
    if p.1 = p.2 then (if p.1 = v then [(J.dLit v).neg] else [])
    else (if p.1 = v then [J.tALit e] else []) ++ (if p.2 = v then [J.tBLit e] else []))
end Graph
/-- The number of variables of `pdGamma J Q`: `n + 3m`. -/
def pdVars (J : Graph) : ℕ := J.n + 3 * J.m
open Classical in
/-- The constraints of `lem:pd-cnf`. -/
noncomputable def pdGamma (J : Graph) (Q : List (Finset (Fin J.n))) : Constraints where
  cls :=
    (List.finRange J.m).flatMap (fun e =>
      let p := Quot.out (J.ends e)
      if p.1 = p.2 then []
      else [[J.dLit p.1, J.dLit p.2, J.zLit e], [(J.zLit e).neg, J.tALit e, J.tBLit e]]) ++
    Q.map (fun q => q.toList.map J.dLit)
  amo := (List.finRange J.n).map J.outLits
end SubexpDeletion
end

section -- From `SubexpDeletion/Randomized.lean` (definitions used by ChallengePD)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
universe v
section IterComp
variable {Q : Type → Type v}
open Classical in
/-- Iterative compression over the vertices `0, 1, …` of `G`: after `i` rounds,
a solution of `G[{0, …, i-1}]` or `none`. Round `i` calls the compression step
`comp G U A₀ k i` (which uses the tape addresses `addr (i :: _)`) when
`A₀ = S ∪ {i}` has `k + 1` vertices. -/
noncomputable def iterUpTo (stepQ : Graph → Q Unit)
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
/-- The algorithm of `lem:itercomp`. -/
noncomputable def iterComp (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k : ℕ) : Prog (WithCoins Q) (Option (Finset (Fin G.n))) :=
  iterUpTo stepQ comp G k G.n
end IterComp
end SubexpDeletion
end

section -- From `SubexpDeletion/PD.lean` (definitions used by ChallengePD)
open Finset Algolean.Algorithms Cslib
namespace SubexpDeletion
/-- `G[X]` is a pseudoforest. -/
def PiPD (G : Graph) (X : Finset (Fin G.n)) : Prop := G.toM.InPi 1 X
/-- `log₂ q` for `thm:pd`: `q` is the largest power of two with `q ≥ 32` and
`q^{19} ≤ s(k)`, or `q = 32`. -/
noncomputable def pdLogQ (k : ℕ) : ℕ :=
  logQ (fun i => (2 : ℝ) ^ (19 * i) ≤ sfun k) (k + 5)
/-- `q` of `thm:pd`. -/
noncomputable def pdQ (k : ℕ) : ℕ := 2 ^ pdLogQ k
/-- The number of trials `τ = ⌈e^{6k/q} ln(3n)⌉`. -/
noncomputable def pdTrials (n k : ℕ) : ℕ :=
  ⌈Real.exp (6 * (k : ℝ) / pdQ k) * Real.log (3 * (n : ℝ))⌉₊
/-- `m* = 7kq + 152 · 6^8 k q^{18}`, the bound on `|V(Gᵢ)| + |E(Gᵢ)|`. -/
def pdMStar (k q : ℕ) : ℕ := 7 * k * q + 152 * 6 ^ 8 * k * q ^ 18
/-- `n* = 3m* + 2Δ · 8kq` with `Δ = 6^8 q^{16}`, the number of variables
every branch is padded to. -/
def pdNStar (k q : ℕ) : ℕ := 3 * pdMStar k q + 2 * (6 ^ 8 * q ^ 16) * (8 * k * q)
/-- The linear form `Σ_v d_v` of a branch on `n` vertices. -/
def dForm (n : ℕ) : List (List ℕ) := [List.replicate n 1]
open Classical in
/-- One branch: pad `pdGamma J Qs` to `N = max(n*, n + 3m)` variables, compute
the numbers `N_j` for the form `Σ_v d_v`; if `N_j > 0` for some `j ≤ ℓ`
(the least one), find a satisfying assignment with `Σ_v d_v = j` by
self-reduction (one `count` query per vertex), map `Sᵢ = {v : d_v = 1}` back
by `back` and output `Sᵢ ∪ D` if it is a solution of `G[U]` of size at most
`k`. -/
noncomputable def pdBranch (G : Graph) (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ)
    (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) := do
  detQ (DelOps.step G)
  let Ni := pdVars J
  let N := max Nst Ni
  let Γ := (pdGamma J Qs).pad Ni (N - Ni)
  let f ← detQ (DelOps.count N Γ (dForm J.n))
  match (List.range (ℓ + 1)).find? (fun j => decide (0 < f [j])) with
  | none => pure none
  | some j => do
    let us ← countReduce N Γ (dForm J.n) (fun f' => decide (0 < f' [j]))
      ((List.finRange J.n).map J.dLit)
    detQ (DelOps.step G)
    let S := back ((univ : Finset (Fin J.n)).filter (fun v => J.dLit v ∈ us)) ∪ D
    if S ⊆ U ∧ S.card ≤ k ∧ PiPD G (U \ S) then pure (some S) else pure none
/-- A branch given by the graph `H[X]` and the sets `Q` of vertices of `X`. -/
noncomputable def pdBranchOf (G : Graph) (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ)
    {E : Type} [Fintype E] (H : MGraph (Fin G.n) E) (X : Finset (Fin G.n))
    (Q : Finset (Finset (Fin G.n))) : Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) :=
  pdBranch G U D k ℓ Nst (H.toGraph X) (Q.toList.map (toLocal X)) (fromLocal X)
/-- One trial of the compression step (tape addresses `pre ++ _`). -/
noncomputable def pdOneTrial (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) := do
  let q := pdQ k
  let res ← structTrial G U A0 k q 1 0 (fun D => PiPD G (U \ D)) pre
  match res with
  | .fail => pure none
  | .sol D => pure (some D)
  | .tuple D B => do
    detQ (DelOps.step G)
    let ℓ := k - D.card
    let t := shortenOf B (ShortState.ofSet G.toM (U \ D))
    let h := ℓ + B.card
    let fams ← detQ (DelOps.sparsify (t.toM.family t.verts B) h (2 * Nat.log 2 q))
    let kept := fams.filter (fun F' => F'.card ≤ 6 ^ 8 * q ^ 16 * h)
    firstSome kept (fun F' =>
      pdBranchOf G U D k ℓ (pdNStar k q) (t.toM.G' t.verts B F') (t.toM.vertsG' t.verts B F')
        (MGraph.Qp B F'))
/-- The compression step of `thm:pd` in round `r` of iterative compression:
`τ` trials, the `t`-th with tape addresses `[r, t, …]`. -/
noncomputable def pdCompress (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) :=
  firstSome (List.range (pdTrials G.n k)) (fun t => pdOneTrial G U A0 k [r, t])
/-- The algorithm of `thm:pd`. -/
noncomputable def pd (G : Graph) (k : ℕ) : Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) :=
  iterComp DelOps.step pdCompress G k
end SubexpDeletion
end

/-! ## The compared theorems -/

namespace SubexpDeletion.Main

open Finset Algolean.Algorithms Cslib

/-- `thm:pd` (Pseudoforest Deletion). Fix any query model `M` that satisfies the
cited results (`CoreAdmissible`: the Ring CSP counting algorithm and the
sparsification theorem at their cited costs, and a polynomial `step`). There
is a constant `C` such that for every multigraph `G` and every `k`, the
randomized algorithm `pd`
* never outputs a wrong answer: on every random tape, an output `some S` is a
  set of at most `k` vertices whose deletion leaves a pseudoforest;
* succeeds with probability at least `2/3` on a YES instance (for all long
  enough tapes);
* runs in time at most `2^{C k / s(k)^{1/19}} (|G| + 2)^C` on every tape,
  where `s(k) = √(log₂(k + 2))`, that is, `2^{O(k / (log k)^{1/38})} |G|^{O(1)}`. -/
theorem pd_correct_and_time (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (∀ (T : ℕ) (ρ : Tape T) (S : Finset (Fin G.n)),
        (pd G k).eval (withTape M ρ) = some S → S.card ≤ k ∧ G.toM.InPi 1 (univ \ S)) ∧
      ((∃ S : Finset (Fin G.n), S.card ≤ k ∧ G.toM.InPi 1 (univ \ S)) →
        ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
          tapeProb T (fun ρ => (pd G k).eval (withTape M ρ) ≠ none)) ∧
      (∀ (T : ℕ) (ρ : Tape T),
        (((pd G k).time (withTape M ρ) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C) := by
  sorry

/-- The hypotheses of `pd_correct_and_time` can be met: some query model
satisfies `CoreAdmissible`. For the sparsification theorem this includes a
proof that set families with the cited number and frequency exist. -/
theorem coreAdmissible_exists : ∃ M : Model DelOps ℕ, CoreAdmissible M := by
  sorry

end SubexpDeletion.Main
