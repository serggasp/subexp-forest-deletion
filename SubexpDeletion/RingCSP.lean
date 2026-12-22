module

public import SubexpDeletion.FVS

@[expose] public section

/-!
# Clauses, at-most-one constraints and the numbers `N_v(Γ)` of `thm:ringcsp`

Definitions behind `thm:ringcsp` of `outputs/subexp-deletion/main.tex`
(Gaspers, *A Refutation of #ETH via Ring CSPs*, Corollary 49 and
Proposition 69), which the algorithms of `thm:pd`, `thm:afd` and `thm:pvc`
use as a cited query.

Variables are natural numbers; an assignment is `ℕ → Bool`. An assignment of
the variables below `N` is `Fin N → Bool`, read as an assignment of all
variables by `CNF.extend` (the others are `false`).

A constraint set `Γ` (`Constraints`) is a list of clauses and a list of
at-most-one constraints. An at-most-one constraint is a list of literals,
which may repeat; it is satisfied when at most one of its entries is true,
counted with multiplicity. A linear form is the list `a` of its coefficients:
the coefficient of variable `i` is `a.getD i 0`. For a list of forms
`forms = [a_1, …, a_b]` and `v = [v_1, …, v_b]`, `numV N Γ forms v` is the
paper's `N_v(Γ)`: the number of assignments of the variables below `N` that
satisfy every constraint of `Γ` and have `Σ_i a_{j,i} x_i = v_j` for every
`j`.
-/

open Finset

namespace SubexpDeletion

namespace Lit

end Lit

namespace CNF

def Satisfiable (φ : CNF) : Prop := ∃ α, φ.Sat α

end CNF

namespace Constraints

end Constraints

end SubexpDeletion
