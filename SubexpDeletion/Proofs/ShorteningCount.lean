module

-- Proof of `SubexpDeletion.shortening_count` produced by pythagoras-prover:4b (sample 1, repair round 0);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.shortening_count`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)







end MGraph





/-- `lem:shortening`(d), final count: from `n' ≤ 2|R| - 1 + e` and
`|R| ≤ 2p + 2e - 2` follows `n' ≤ 4p + 5e - 5`. -/
theorem shortening_count (n R p e : ℤ) (h1 : n ≤ 2 * R - 1 + e)
    (h2 : R ≤ 2 * p + 2 * e - 2) :
    n ≤ 4 * p + 5 * e - 5 := by
  have h3 : 2 * R ≤ 4 * p + 4 * e - 4 := by
    have h3₁ : 2 * R ≤ 2 * (2 * p + 2 * e - 2) := by
      -- Multiply both sides of h2 by 2
      linarith
    -- Simplify the right-hand side of h3₁
    linarith

  have h4 : 2 * R - 1 + e ≤ 4 * p + 5 * e - 5 := by
    have h4₁ : 2 * R - 1 + e ≤ (4 * p + 4 * e - 4) - 1 + e := by
      -- Use the fact that 2 * R ≤ 4 * p + 4 * e - 4 to bound 2 * R - 1 + e
      linarith
    -- Simplify the right-hand side of h4₁
    linarith

  have h5 : n ≤ 4 * p + 5 * e - 5 := by
    -- Use the transitivity of the ≤ relation to combine h1 and h4
    linarith

  exact h5


end SubexpDeletion

#print axioms SubexpDeletion.shortening_count
