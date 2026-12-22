module

public import SubexpDeletion.RingCSP

@[expose] public section

/-!
# `thm:pvc`: 3-Path Vertex Cover in time `2^{O(k λ(k))} · |I|^{O(1)}`

`λ(k) = log log k / √(log k)`. Following the paper: compute the Xiao–Kou
kernel (at most `5k'` vertices, cited), encode it by the 3-CNF formula with a
variable `x_v` per vertex and a clause `x_u ∨ x_v ∨ x_w` per path `u – v – w`,
and compute with `thm:ringcsp`(a) (cited) the number of satisfying
assignments of each size `Σ_v x_v`; the answer is yes iff one of size at most
`k'` exists.

Scope: the decision version here; the search version (self-reduction) is in
`PVCSearch.lean`. Polynomial space is not formalised.

Cost model as in `FVS.lean` (Algolean `Prog`/`Model`): `kernel` and `count`
are the cited algorithms; `step G` is one round of our own polynomial-time
work on an instance built from `G` (here: building the formula, of size
polynomial in `|I|`). The CNF model and the numbers `N_v` are those of
`SubexpDeletion.RingCSP`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-! ## 3-Path Vertex Cover -/

namespace Graph

end Graph

end SubexpDeletion
