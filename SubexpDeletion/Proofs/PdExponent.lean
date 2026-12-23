module

-- Proof of `SubexpDeletion.pd_exponent` produced by claude-haiku (fallback, compile round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.pd_exponent`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)







end MGraph






/-- Proof of `thm:pd`, time exponent: if `q > 0` and `q^19 ≤ s < (2q)^19`,
then `17k/q + c k q^18 / s ≤ (34 + 2c) k / s^{1/19}`. -/
theorem pd_exponent (k q s c : ℝ) (hk : 0 ≤ k) (hc : 0 ≤ c) (hq : 0 < q)
    (hs1 : q ^ 19 ≤ s) (hs2 : s < (2 * q) ^ 19) :
    17 * k / q + c * k * q ^ 18 / s ≤ (34 + 2 * c) * k / s ^ ((1 : ℝ) / 19) := by
  have hs0 : 0 < s := lt_of_lt_of_le (pow_pos hq 19) hs1
  set t : ℝ := s ^ ((1 : ℝ) / 19) with ht_def
  have ht0 : 0 < t := by
    rw [ht_def]
    positivity
  have ht27 : t ^ 19 = s := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hqt : q ≤ t := by
    by_contra h
    push_neg at h
    have h2 : t ^ 19 < q ^ 19 := by gcongr
    linarith
  have htq : t ≤ 2 * q := by
    by_contra h
    push_neg at h
    have h2 : (2 * q) ^ 19 < t ^ 19 := by gcongr
    linarith
  have h1 : 17 * k / q ≤ 34 * k / t := by
    rw [div_le_div_iff₀ hq ht0]
    nlinarith [mul_le_mul_of_nonneg_left htq hk]
  have hck : 0 ≤ c * k := mul_nonneg hc hk
  have h3 : q ^ 18 ≤ t ^ 18 := pow_le_pow_left₀ hq.le hqt 18
  have h4 : q ^ 18 * t ≤ t ^ 18 * t := mul_le_mul_of_nonneg_right h3 ht0.le
  have h6 : c * k * (q ^ 18 * t) ≤ c * k * (t ^ 18 * t) := mul_le_mul_of_nonneg_left h4 hck
  have h7 : 0 ≤ c * k * t ^ 19 := mul_nonneg hck (pow_nonneg ht0.le 19)
  have h2 : c * k * q ^ 18 / s ≤ 2 * c * k / t := by
    rw [← ht27, div_le_div_iff₀ (pow_pos ht0 19) ht0]
    nlinarith [h6, h7]
  have h5 : (34 + 2 * c) * k / t = 34 * k / t + 2 * c * k / t := by ring
  linarith [h1, h2, h5]

end SubexpDeletion

#print axioms SubexpDeletion.pd_exponent
