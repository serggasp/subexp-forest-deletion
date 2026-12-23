module

-- Proof of `SubexpDeletion.trial_prob` produced by claude-haiku (fallback, compile round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.trial_prob`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)







end MGraph


lemma aux_exp_neg_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have hE : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx0
  have hyE : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  have hEpos : 0 < Real.exp x := Real.exp_pos x
  have hP : 1 ≤ (1 - x / 2) * (1 + x + x ^ 2 / 2) := by
    nlinarith [mul_nonneg hx0 (show (0:ℝ) ≤ 2 - x ^ 2 by nlinarith)]
  by_contra h
  push_neg at h
  nlinarith [mul_lt_mul_of_pos_right h hEpos,
    mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 1 - x / 2 by linarith)]

/-- `prop:pd-trial`, probability of `k` successful steps:
`(1 - 3/q)^k ≥ e^{-6k/q}` for `q ≥ 32`. -/
theorem trial_prob (q : ℝ) (hq : 32 ≤ q) (k : ℕ) :
    Real.exp (-6 * k / q) ≤ (1 - 3 / q) ^ k := by
  have hq0 : 0 < q := by linarith
  have hx0 : 0 ≤ 6 / q := by positivity
  have hx1 : 6 / q ≤ 1 := by
    rw [div_le_one hq0]; linarith
  have h3 : 3 / q = 6 / q / 2 := by ring
  have hb : Real.exp (-(6 / q)) ≤ 1 - 3 / q := by
    rw [h3]; exact aux_exp_neg_le (6 / q) hx0 hx1
  have hle1 : 3 / q ≤ 1 := by
    rw [h3]; linarith
  have hpos : 0 ≤ 1 - 3 / q := by linarith
  have heq : Real.exp (-6 * k / q) = (Real.exp (-(6 / q))) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hb k





end SubexpDeletion

#print axioms SubexpDeletion.trial_prob
