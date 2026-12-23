module

-- Proof of `SubexpDeletion.trial_size` produced by pythagoras-prover:4b (sample 1, repair round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.trial_size`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)







end MGraph



/-- `prop:pd-trial`, size of `B`: `k + 1 + 2q(2k + 1) ≤ 7kq` for
`k ≥ 1`, `q ≥ 32`. -/
theorem trial_size (k q : ℕ) (hk : 1 ≤ k) (hq : 32 ≤ q) :
    k + 1 + 2 * q * (2 * k + 1) ≤ 7 * k * q := by
  have h_main : k + 1 + 2 * q * (2 * k + 1) ≤ 7 * k * q := by
    have h₁ : 0 ≤ k := by linarith
    have h₂ : 0 ≤ q := by linarith
    have h₃ : 0 ≤ 2 * k := by positivity
    have h₄ : 0 ≤ 2 * q := by positivity
    have h₅ : 0 ≤ 2 * k * q := by positivity
    -- Use the fact that k ≥ 1 and q ≥ 32 to prove the inequality
    have h₆ : 7 * k * q ≥ k + 1 + 2 * q * (2 * k + 1) := by
      have h₇ : 3 * k * q ≥ k + 1 + 2 * q := by
        -- Prove that 3 * k * q ≥ k + 1 + 2 * q
        have h₈ : k ≥ 1 := hk
        have h₉ : q ≥ 32 := hq
        have h₁₀ : 3 * k * q ≥ k + 1 + 2 * q := by
          nlinarith [mul_pos (by linarith : (0 : ℕ) < k) (by linarith : (0 : ℕ) < q),
            mul_pos (by linarith : (0 : ℕ) < k) (by linarith : (0 : ℕ) < q)]
        linarith
      -- Use the above inequality to prove the main inequality
      have h₁₁ : 7 * k * q ≥ k + 1 + 2 * q * (2 * k + 1) := by
        have h₁₂ : 2 * q * (2 * k + 1) = 4 * k * q + 2 * q := by
          ring
        have h₁₃ : k + 1 + 2 * q * (2 * k + 1) = k + 1 + 4 * k * q + 2 * q := by
          rw [h₁₂]
          <;> ring
        have h₁₄ : 7 * k * q ≥ k + 1 + 4 * k * q + 2 * q := by
          nlinarith [h₇]
        linarith
      linarith
    linarith
  exact h_main




end SubexpDeletion

#print axioms SubexpDeletion.trial_size
