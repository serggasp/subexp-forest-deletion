module

public import SubexpDeletion.PVC

@[expose] public section

/-!
# `lem:pd-cnf`: the pseudoforest constraints

Statement of `lem:pd-cnf` of `outputs/subexp-deletion/main.tex`, with the
constraint model of `SubexpDeletion.RingCSP` (clauses and at-most-one
constraints).

Given a multigraph `J` (a `Graph`, so `n` vertices and `m` edge occurrences,
loops and parallel edges allowed) and a list `Q` of vertex sets of size at
most two, `pdGamma J Q` is a set of clauses and at-most-one constraints on the
variables below `pdVars J = n + 3m`, laid out as follows.

* `d_v` is variable `v` for each vertex `v < n`.
* For edge `e` with ends `(a, b) = Quot.out (J.ends e)`: `t_{e,a}` is
  `n + 3e`, `t_{e,b}` is `n + 3e + 1` and `z_e` is `n + 3e + 2`.
  (They are used only when `a ≠ b`.)

Constraints: for each non-loop edge `e = ab`, the clauses `d_a ∨ d_b ∨ z_e`
and `¬z_e ∨ t_{e,a} ∨ t_{e,b}`; for each vertex `v`, the at-most-one
constraint on the out-literals of `v`, which are the `t_{e,v}` and one `¬d_v`
per loop at `v`; and one clause `⋁_{v ∈ q} d_v` per `q ∈ Q`.

The paper's "in polynomial time" is not stated here: `pdGamma` is pure Lean
code, and its cost is charged where it is used (`thm:pd`).
-/

open Finset

namespace SubexpDeletion

namespace Graph

end Graph

end SubexpDeletion
