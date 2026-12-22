module

public import SubexpDeletion.PVC

@[expose] public section

/-!
# `lem:afd-count`: the Cut&Count constraints for Almost Forest Deletion

Statement of `lem:afd-count` of `outputs/subexp-deletion/main.tex`, with the
constraint model and the numbers `N_v` of `SubexpDeletion.RingCSP`.

A branch is a multigraph `J` (a `Graph`), a list `Q` of vertex sets of size
at most two and a deletion budget `k'`. A pair `(X, M)` with `M ⊆ X ⊆ V` is
*admissible* if `|V \ X| ≤ k'` and `V \ X` meets every set of `Q`; `F_j` is
the set of admissible pairs in which `M` meets every component of `J[X]` and
`|M| + |E(J[X])| = |X| + j`. Each vertex has weights `w^s_v, w^μ_v`, and
`w(X, M) = Σ_{v ∈ X} w^s_v + Σ_{v ∈ M} w^μ_v`.

Variables of `afdGamma`: `s_v = v`, `μ_v = n + v`, `c_v = 2n + v` for each
vertex and `y_e = 3n + e` for each edge, so `3n + m` in all (`afdVars`). The
constraints are clauses only. The three linear forms (`afdForms`) are
`Σ_v s_v`, `Σ_v μ_v + Σ_e y_e` and `Σ_v w^s_v s_v + Σ_v w^μ_v μ_v`.

The paper's extraction ("`2|V|` further calls produce a pair") is justified
by `numV_split` (the two refinements of a restriction sum to it) and
`afdGamma_restrict_odd` (a restriction fixing every `s_v` and `μ_v` has an
odd number exactly when the pair is in the bin). The paper's "in polynomial
time" is not stated: `afdGamma` is pure Lean code, and its cost is charged
where it is used (`thm:afd`).
-/

open Finset

namespace SubexpDeletion

/-! ## Restrictions and padding -/

/-! ## The formula of `lem:afd-count` -/

namespace Graph

/-- `(X, M)` is admissible: `M ⊆ X`, `|V \ X| ≤ k'` and `V \ X` meets every
set of `Q`. -/
def AfdAdmissible (J : Graph) (Q : List (Finset (Fin J.n))) (k' : ℕ)
    (X M : Finset (Fin J.n)) : Prop :=
  M ⊆ X ∧ (univ \ X).card ≤ k' ∧ ∀ q ∈ Q, ∃ v ∈ q, v ∉ X

/-- `(X, M) ∈ F_j`: admissible, `M` meets every component of `J[X]`, and
`|M| + |E(J[X])| = |X| + j`. -/
def InFj (J : Graph) (Q : List (Finset (Fin J.n))) (k' j : ℕ)
    (X M : Finset (Fin J.n)) : Prop :=
  J.AfdAdmissible Q k' X M ∧ J.toM.MeetsAllComps X M ∧
    M.card + (J.toM.edgesIn X).card = X.card + j

/-- `w(X, M) = Σ_{v ∈ X} w^s_v + Σ_{v ∈ M} w^μ_v`. -/
def afdWeight (J : Graph) (ws wm : Fin J.n → ℕ) (X M : Finset (Fin J.n)) : ℕ :=
  ∑ v ∈ X, ws v + ∑ v ∈ M, wm v

end Graph

/-- The unit clauses fixing `s_v = [v ∈ X]` and `μ_v = [v ∈ M]`. -/
noncomputable def afdFix (J : Graph) (X M : Finset (Fin J.n)) : List Lit :=
  (List.finRange J.n).flatMap (fun v =>
    [if v ∈ X then J.sLit v else (J.sLit v).neg, if v ∈ M then J.muLit v else (J.muLit v).neg])

end SubexpDeletion
