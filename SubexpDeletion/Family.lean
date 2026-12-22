module

public import SubexpDeletion.Basic

@[expose] public section

/-!
# `lem:family`: the hitting-set family

Statement of `lem:family` of `outputs/subexp-deletion/main.tex`.

## Representation

The graph is `G[U]` for a multigraph `G : MGraph V E` and a vertex set `U`
(in `thm:pd` this is the shortened state `t.toM[t.verts]` of
`SubexpDeletion.Shortening`). `B ⊆ U` and `G - B` is `G[U \ B]`; for
`S ⊆ V`, `G - S` is `G[U \ S]`. Vertices of `S` outside `U` are allowed and
only make the size bounds weaker.

* An *outside component* is the vertex set of a component of `G[U \ B]`;
  `outComps U B` is the set of these vertex sets, and a component is
  identified with its vertex set (`FSym.z T` for `T ∈ outComps U B`).
* `mult u T = |E_G({u}, T)|`, `N_B(T) = {u ∈ B : mult u T ≥ 1}` (`NB`).
* Core edges are the edges of `G[B]` (both ends in `B`, loops included).
* `ex(T)` is `G.excess T`; for a component `T` this is `|E(T)| - |T| + 1`.
* Symbols are `FSym.x v` (`x_v`, `v ∈ B`), `FSym.z T` (the flag `z_T`) and
  `FSym.a e` (the flag `a_e`). The (C3) set of a core edge `e` is
  `{a_e} ∪ {x_v : v ∈ B, v an end of e}`, which is `{x_u, a_e}` for a loop.
* `G'` (`lem:family`(b)) is the multigraph `G' F'` on the vertex set
  `vertsG' F' = B ∪ ⋃ kept components` whose edge type is the subtype of
  `edgesG' F'` = kept core edges, edges of kept components and their
  attachment edges. It is not an induced subgraph of `G`: omitted core
  edges are dropped.
* `Q'` is `Qp B F'`, the flagless sets of `F'` read as sets of vertices of
  `B`, as a `Finset`, so equal sets are identified (this only shrinks `Q'`).

The paper's "in polynomial time" for building `F(G,B)`, `X_S` and `G'` is not
formalised.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : MGraph V E)

/-- `α_T(S) = Σ_{u ∈ B \ S} mult(u, T)`. -/
noncomputable def alpha (B S T : Finset V) : ℕ := ∑ u ∈ B \ S, G.mult u T

/-- `T` is active for `S`: it does not meet `S`, and `α_T(S) ≥ 2`, or
`ex(T) ≥ 1` and `α_T(S) ≥ 1`. -/
def Active (B S T : Finset V) : Prop :=
  Disjoint T S ∧ (2 ≤ G.alpha B S T ∨ (1 ≤ G.excess T ∧ 1 ≤ G.alpha B S T))

open Classical in
/-- `X_S = {x_v : v ∈ S ∩ B} ∪ {z_T : T hit or active} ∪
{a_e : e a core edge with no end in S}`. -/
noncomputable def XS (U B S : Finset V) : Finset (FSym V E) :=
  (S ∩ B).image FSym.x ∪
  ((G.outComps U B).filter (fun T => ¬ Disjoint T S ∨ G.Active B S T)).image FSym.z ∪
  ((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S)).image FSym.a

/-- `X` meets every set of the family `𝓕`. -/
def Hits (X : Finset (FSym V E)) (𝓕 : Finset (Finset (FSym V E))) : Prop :=
  ∀ A ∈ 𝓕, ∃ y ∈ A, y ∈ X

section Kept

variable (U B : Finset V) (F' : Finset (Finset (FSym V E)))

end Kept

end MGraph

end SubexpDeletion
