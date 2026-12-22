module

public import Mathlib
public import SubexpDeletion.Defs

@[expose] public section

/-!
# Finite multigraphs, components and excess

Model used for the formal statements of
"Subexponential Parameterized Algorithms for Pseudoforest Deletion and
Almost Forest Deletion" (`outputs/subexp-deletion/main.tex`).

A multigraph has a vertex type `V` and an edge type `E`; every edge has an
unordered pair of ends (`Sym2 V`), so loops (`s(v, v)`) and parallel edges
(two edges with the same ends) are allowed. Instead of building new graph
objects for `G - S` or `G[X]`, every notion below takes a vertex set
`X : Finset V` and talks about the induced subgraph `G[X]`: its edges are
the edges with both ends in `X`. So `G - S` is `G[univ \ S]`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

/-- `M` meets every component of `G[X]`. -/
def MeetsAllComps (X M : Finset V) : Prop :=
  ∀ v ∈ X, ∃ w ∈ M, (G.adjGraph X).Reachable v w

/-- `C ⊆ X` is a union of components of `G[X]`: along every edge of `G[X]`,
both ends are in `C` or neither is. (`C` is the set where a 0/1 colouring
that is constant on every edge takes the value 1.) -/
def EdgeClosed (X C : Finset V) : Prop :=
  ∀ e ∈ G.edgesIn X, ∀ u ∈ G.ends e, ∀ w ∈ G.ends e, (u ∈ C ↔ w ∈ C)

end MGraph

end SubexpDeletion
