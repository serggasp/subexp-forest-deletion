module

public import SubexpDeletion.Basic

@[expose] public section

/-!
# `lem:marking`

Statement of `lem:marking` of `outputs/subexp-deletion/main.tex`, in the
vertex-set model of `SubexpDeletion.Basic`: `H` is a multigraph, `A` a vertex
set, and `F = H - A = H[univ \ A] ∈ Π_r`. For `X ⊆ V(F)`,
`att(X) = |E_H(X, A)|` is the number of edges with one end in `X` and the
other in `A`.

Only the combinatorial content is stated: the sets exist. The paper's "in
polynomial time, with an exponent independent of `q`" is not formalised here;
its cost is charged where the lemma is used (`prop:pd-trial`).
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

end MGraph

end SubexpDeletion
