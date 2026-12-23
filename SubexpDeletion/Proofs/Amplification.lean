module

-- Proof of `SubexpDeletion.amplification` produced by claude-haiku (fallback, compile round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.amplification`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)







end MGraph




/-- Proof of `thm:pd`, amplification: if one trial succeeds with
probability at least `p ∈ (0, 1]` and `τ ≥ ln N / p` with `N ≥ 1`, then
`τ` independent trials all fail with probability at most `1/N`. -/
theorem amplification (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (N : ℝ) (hN : 1 ≤ N)
    (τ : ℕ) (hτ : Real.log N / p ≤ τ) :
    (1 - p) ^ τ ≤ 1 / N := by
  have hNpos : 0 < N := by linarith
  have hlogle : Real.log N ≤ (τ : ℝ) * p := by
    rw [div_le_iff₀ hp] at hτ
    linarith
  have h1 : (1 - p) ^ τ ≤ Real.exp ((τ : ℝ) * (-p)) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp (-p)
    linarith
  have h2 : Real.exp ((τ : ℝ) * (-p)) ≤ Real.exp (-Real.log N) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h3 : Real.exp (-Real.log N) = 1 / N := by
    rw [Real.exp_neg, Real.exp_log hNpos, one_div]
  calc (1 - p) ^ τ ≤ Real.exp ((τ : ℝ) * (-p)) := h1
    _ ≤ Real.exp (-Real.log N) := h2
    _ = 1 / N := h3



end SubexpDeletion

#print axioms SubexpDeletion.amplification
