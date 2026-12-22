module

public import Mathlib
public import Algolean.QueryModel

@[expose] public section

/-!
# Definitions used by the compared statements

Every definition that a theorem in `ChallengePD.lean`, `ChallengeAFD.lean` or
`ChallengeFVSPVC.lean` mentions, gathered in one module so that the Challenge
files can repeat them verbatim: Lean names the auxiliary `match` functions and
proofs of a definition after the first definition in the same module that needed
them, so the Challenge files and the development must elaborate the definitions
in one module and in the same order. The definitions used by all three Challenge
files come first, then those used by two, then those used by one. Each section
comment names the statement file a block came from and the Challenge files that
use it.
-/

section
-- From `SubexpDeletion/Basic.lean` (definitions used by all three Challenge files)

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

section
-- From `SubexpDeletion/FVS.lean` (definitions used by all three Challenge files)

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

section
-- From `SubexpDeletion/RingCSP.lean` (definitions used by all three Challenge files)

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

section
-- From `SubexpDeletion/Basic.lean` (definitions used by ChallengePD and ChallengeAFD)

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

section
-- From `SubexpDeletion/RingCSP.lean` (definitions used by ChallengePD and ChallengeAFD)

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

section
-- From `SubexpDeletion/Marking.lean` (definitions used by ChallengePD and ChallengeAFD)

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

section
-- From `SubexpDeletion/Shortening.lean` (definitions used by ChallengePD and ChallengeAFD)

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

section
-- From `SubexpDeletion/Family.lean` (definitions used by ChallengePD and ChallengeAFD)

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

section
-- From `SubexpDeletion/Randomized.lean` (definitions used by ChallengePD and ChallengeAFD)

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

section
-- From `SubexpDeletion/FVS.lean` (definitions used by ChallengeAFD and ChallengeFVSPVC)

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

section
-- From `SubexpDeletion/PdCNF.lean` (definitions used by ChallengePD)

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

section
-- From `SubexpDeletion/Randomized.lean` (definitions used by ChallengePD)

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

section
-- From `SubexpDeletion/PD.lean` (definitions used by ChallengePD)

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

section
-- From `SubexpDeletion/AfdCount.lean` (definitions used by ChallengeAFD)

open Finset

namespace SubexpDeletion

namespace Graph

/-- `s_v`: vertex `v` survives (is in `X`). -/
def sLit (J : Graph) (v : Fin J.n) : Lit := ⟨v.val, true⟩
/-- `μ_v`: vertex `v` is a marker (is in `M`). -/
def muLit (J : Graph) (v : Fin J.n) : Lit := ⟨J.n + v.val, true⟩
/-- `c_v`: the colour of `v`. -/
def cLit (J : Graph) (v : Fin J.n) : Lit := ⟨2 * J.n + v.val, true⟩
/-- `y_e`: edge `e` survives (both ends in `X`). -/
def yLit (J : Graph) (e : Fin J.m) : Lit := ⟨3 * J.n + e.val, true⟩

end Graph

/-- The number of variables of `afdGamma J Q`: `3n + m`. -/
def afdVars (J : Graph) : ℕ := 3 * J.n + J.m

open Classical in
/-- The constraints (all clauses) of `lem:afd-count`. -/
noncomputable def afdGamma (J : Graph) (Q : List (Finset (Fin J.n))) : Constraints where
  cls :=
    (List.finRange J.n).flatMap (fun v =>
      [[(J.muLit v).neg, J.sLit v], [(J.cLit v).neg, J.sLit v], [(J.muLit v).neg, J.cLit v]]) ++
    (List.finRange J.m).flatMap (fun e =>
      let p := Quot.out (J.ends e)
      let y := J.yLit e
      (if p.1 = p.2 then [[y.neg, J.sLit p.1], [y, (J.sLit p.1).neg]]
       else [[y.neg, J.sLit p.1], [y.neg, J.sLit p.2], [y, (J.sLit p.1).neg, (J.sLit p.2).neg]]) ++
      [[y.neg, (J.cLit p.1).neg, J.cLit p.2], [y.neg, J.cLit p.1, (J.cLit p.2).neg]]) ++
    Q.map (fun q => q.toList.map (fun v => (J.sLit v).neg))
  amo := []

/-- The three linear forms of `lem:afd-count`: `Σ_v s_v`,
`Σ_v μ_v + Σ_e y_e` and `Σ_v w^s_v s_v + Σ_v w^μ_v μ_v`. -/
def afdForms (J : Graph) (ws wm : Fin J.n → ℕ) : List (List ℕ) :=
  [List.replicate J.n 1,
   List.replicate J.n 0 ++ List.replicate J.n 1 ++ List.replicate J.n 0 ++ List.replicate J.m 1,
   List.ofFn ws ++ List.ofFn wm]

end SubexpDeletion

end

section
-- From `SubexpDeletion/Randomized.lean` (definitions used by ChallengeAFD)

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

universe v

/-- `R`-valued weights in `{1, …, R}` for `0, …, len - 1`, drawn at the
addresses `addr (pre ++ [i])`. -/
def drawList {Q : Type → Type v} (pre : List ℕ) (R : ℕ) : ℕ → Prog (WithCoins Q) (List ℕ)
  | 0 => pure []
  | n + 1 => do
      let ws ← drawList pre R n
      let w ← draw (Q := Q) (addr (pre ++ [n])) (R - 1)
      pure (ws ++ [w.val + 1])

end SubexpDeletion

end

section
-- From `SubexpDeletion/AFD.lean` (definitions used by ChallengeAFD)

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-- `log₂ q` for `thm:afd`: `q` is the largest power of two with `q ≥ 32`
and `q^{19} ≤ s(κ)`, or `q = 32`. -/
noncomputable def afdLogQ (κ : ℕ) : ℕ :=
  logQ (fun i => (2 : ℝ) ^ (19 * i) ≤ sfun κ) (κ + 5)

/-- `q` of `thm:afd`. -/
noncomputable def afdQ (κ : ℕ) : ℕ := 2 ^ afdLogQ κ

/-- `σ = 7 + 72 · 6^8`: every branch has `|V(J)| + |E(J)| ≤ σ κ q^{18}`. -/
def afdSigma : ℕ := 7 + 72 * 6 ^ 8

/-- `n* = 3σκq^{18} + 2 · 6^8 q^{16} · 8qκ`, the number of variables every
branch is padded to. -/
def afdNStar (κ q : ℕ) : ℕ := 3 * afdSigma * κ * q ^ 18 + 2 * (6 ^ 8 * q ^ 16) * (8 * q * κ)

/-- The number of trials `⌈4 e^{6k/q}⌉`. -/
noncomputable def afdTrials (k ℓ : ℕ) : ℕ :=
  ⌈4 * Real.exp (6 * (k : ℝ) / afdQ (k + ℓ))⌉₊

/-- A solution of Almost Forest Deletion: `|S| ≤ k` and `ex(G - S) ≤ ℓ`. -/
def Graph.IsAFDSol (G : Graph) (k ℓ : ℕ) (S : Finset (Fin G.n)) : Prop :=
  S.card ≤ k ∧ G.toM.excess (univ \ S) ≤ ℓ

/-- The specifications used by `thm:afd`: those of `CoreAdmissible`
(`thm:ringcsp`, `thm:sparsify`, polynomial `step`), and
* Bafna–Berman–Fujito: on a simple `G[U]`, a feedback vertex set of `G[U]` of
  size at most twice that of every feedback vertex set, at polynomial cost. -/
structure AFDAdmissible (M : Model DelOps ℕ) : Prop extends CoreAdmissible M where
  approx_correct : ∀ (G : Graph) (U : Finset (Fin G.n)), G.SimpleOn U →
    G.IsFVSOn U (M.evalQuery (DelOps.approx G U)) ∧
      ∀ S, G.IsFVSOn U S → (M.evalQuery (DelOps.approx G U)).card ≤ 2 * S.card
  approx_cost : ∃ C : ℕ, ∀ (G : Graph) (U : Finset (Fin G.n)),
    (M.cost (DelOps.approx G U) : ℝ) ≤ ((G.size : ℝ) + 2) ^ C

/-- The test of a bin `(j, t)` of `lem:afd-count` on the numbers `g`:
`Σ_{|V| - k' ≤ a ≤ |V|} g [a, a + j, t]` is odd. -/
def afdOdd (n k' : ℕ) (g : List ℕ → ℕ) (j t : ℕ) : Bool :=
  decide ((∑ a ∈ Finset.Icc (n - k') n, g [a, a + j, t]) % 2 = 1)

/-- The bins `(j, t)` with `j ≤ min(ℓ, |E(J)|)` and `t ≤ 2|V(J)| R`, in
order. -/
def afdBins (ℓ n m R : ℕ) : List (ℕ × ℕ) :=
  (List.range (min ℓ m + 1)).flatMap (fun j => (List.range (2 * n * R + 1)).map (fun t => (j, t)))

open Classical in
/-- One branch `(J, Qs, k - |D|)`: draw the weights `w^s_v, w^μ_v` in
`{1, …, 4|V(J)|}` (addresses `pre ++ [0, v]` and `pre ++ [1, v]`), pad
`afdGamma J Qs` to `N = max(n*, 3n + m)` variables, compute all numbers
`N_v` for the three forms of `afdForms`; at the first bin `(j, t)` whose sum
is odd, extract `(X, M)` by `2|V(J)|` further `count` queries on restrictions
(unit clauses), and output `(V(J) \ X) ∪ D` after verifying it in `G`. -/
noncomputable def afdBranch (G : Graph) (k ℓ : ℕ) (D : Finset (Fin G.n)) (Nst : ℕ)
    (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) := do
  let R := 4 * J.n
  let wsL ← drawList (Q := DelOps) (pre ++ [0]) R J.n
  let wmL ← drawList (Q := DelOps) (pre ++ [1]) R J.n
  let ws : Fin J.n → ℕ := fun v => wsL.getD v.val 1
  let wm : Fin J.n → ℕ := fun v => wmL.getD v.val 1
  let k' := k - D.card
  detQ (DelOps.step G)
  let Ni := afdVars J
  let N := max Nst Ni
  let Γ := (afdGamma J Qs).pad Ni (N - Ni)
  let f ← detQ (DelOps.count N Γ (afdForms J ws wm))
  match (afdBins ℓ J.n J.m R).find? (fun jt => afdOdd J.n k' f jt.1 jt.2) with
  | none => pure none
  | some jt => do
    let us ← countReduce N Γ (afdForms J ws wm) (fun g => afdOdd J.n k' g jt.1 jt.2)
      ((List.finRange J.n).flatMap (fun v => [J.sLit v, J.muLit v]))
    detQ (DelOps.step G)
    let Xl := (univ : Finset (Fin J.n)).filter (fun v => J.sLit v ∈ us)
    let S := back (univ \ Xl) ∪ D
    if G.IsAFDSol k ℓ S then pure (some S) else pure none

/-- A branch given by the graph `H[X]` and the sets `Q`. -/
noncomputable def afdBranchOf (G : Graph) (k ℓ : ℕ) (D : Finset (Fin G.n)) (Nst : ℕ)
    {E : Type} [Fintype E] (H : MGraph (Fin G.n) E) (X : Finset (Fin G.n))
    (Q : Finset (Finset (Fin G.n))) (pre : List ℕ) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) :=
  afdBranch G k ℓ D Nst (H.toGraph X) (Q.toList.map (toLocal X)) (fromLocal X) pre

open Classical in
/-- One trial of `thm:afd` (tape addresses `pre ++ _`). -/
noncomputable def afdOneTrial (G : Graph) (k ℓ : ℕ) (A0 : Finset (Fin G.n)) (pre : List ℕ) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) := do
  let q := afdQ (k + ℓ)
  let res ← structTrial G univ A0 k q 0 ℓ (fun D => G.toM.excess (univ \ D) ≤ ℓ) (pre ++ [0])
  match res with
  | .fail => pure none
  | .sol D => pure (some D)
  | .tuple D B => do
    detQ (DelOps.step G)
    let k' := k - D.card
    let t := shortenOf B (ShortState.ofSet G.toM (univ \ D))
    let h := k' + B.card + ℓ
    let fams ← detQ (DelOps.sparsify (t.toM.family t.verts B) h (2 * Nat.log 2 q))
    let kept := fams.filter (fun F' => F'.card ≤ 6 ^ 8 * q ^ 16 * h)
    firstSome ((List.range kept.length).zip kept) (fun bF =>
      afdBranchOf G k ℓ D (afdNStar (k + ℓ) q)
        (t.toM.G' t.verts B bF.2) (t.toM.vertsG' t.verts B bF.2) (MGraph.Qp B bF.2)
        (pre ++ [1, bF.1]))

open Classical in
/-- The algorithm of `thm:afd`. -/
noncomputable def afd (G : Graph) (k ℓ : ℕ) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) := do
  detQ (DelOps.step G)
  if G.toM.excess univ ≤ ℓ then pure (some ∅)
  else if G.n ≤ k then pure (some univ)
  else if k = 0 then pure none
  else do
    let A ← detQ (DelOps.approx (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G))
    detQ (DelOps.step G)
    let A0 := FVSAlg.project G (A ∪ FVSAlg.loopVerts G)
    if 2 * (k + ℓ) < A0.card then pure none
    else if A0.card ≤ k then pure (some A0)
    else firstSome (List.range (afdTrials k ℓ)) (fun t => afdOneTrial G k ℓ A0 [t])

end SubexpDeletion

end

section
-- From `SubexpDeletion/FVS.lean` (definitions used by ChallengeFVSPVC)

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

section
-- From `SubexpDeletion/RingCSP.lean` (definitions used by ChallengeFVSPVC)

open Finset

namespace SubexpDeletion

namespace CNF

/-- Every clause has at most three literals. -/
def Width3 (φ : CNF) : Prop := ∀ c ∈ φ, c.length ≤ 3

end CNF

end SubexpDeletion

end

section
-- From `SubexpDeletion/PVC.lean` (definitions used by ChallengeFVSPVC)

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

section
-- From `SubexpDeletion/PVCSearch.lean` (definitions used by ChallengeFVSPVC)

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

section
-- From `SubexpDeletion/RPVC.lean` (definitions used by ChallengeFVSPVC)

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

section
-- From `SubexpDeletion/AFD.lean` (definitions used by no Challenge file)

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-- The weight `Σ_{x ∈ A} (w x + 1)` of `A` for weights in `{1, …, R}`. -/
def isoWeight {u R : ℕ} (w : Fin u → Fin R) (A : Finset (Fin u)) : ℕ :=
  ∑ x ∈ A, ((w x).val + 1)

open Classical in
/-- The isolation lemma in Ta-Shma's form, cited in `sec:afd` of the paper: for a non-empty family of subsets of a ground
set of size `u` and `R ≥ 2`, at least a `(1 - 1/R)^u` fraction of the weight
functions into `{1, …, R}` have a unique minimum-weight member. -/
def IsolationLemma : Prop :=
  ∀ (u R : ℕ) (𝒜 : Finset (Finset (Fin u))), 2 ≤ R → 𝒜.Nonempty →
    ((1 : ℝ) - 1 / R) ^ u ≤
      ((univ.filter (fun w : Fin u → Fin R =>
          ∃ A ∈ 𝒜, ∀ A' ∈ 𝒜, A' ≠ A → isoWeight w A < isoWeight w A')).card : ℝ) /
        (R : ℝ) ^ u

end SubexpDeletion

end
