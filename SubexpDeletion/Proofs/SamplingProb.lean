module

-- Proof of `SubexpDeletion.sampling_prob` produced by claude-haiku (fallback, compile round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.sampling_prob`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)







end MGraph

/-- `lem:sampling`, probability bound. Pick `i` uniformly from `m` witnesses
and then one of the `a i ≥ q` attachment edges of witness `i` uniformly;
`b i ≤ a i` of them have their end in `A` outside `S`. The probability of a
bad edge is `(1/m) Σ_i b i / a i`. If at most `k` witnesses lie outside `J`,
`Σ_{i ∈ J} b i ≤ |J| + |A| + ℓ'` and `m > q (k + |A| + ℓ')` with `q ≥ 32`,
this probability is below `3/q`. (`A` and `ℓ'` are the numbers `|A|`, `ℓ'`.) -/
theorem sampling_prob (m k A l q : ℕ) (J : Finset (Fin m)) (a b : Fin m → ℕ)
    (hq : 32 ≤ q) (ha : ∀ i, q ≤ a i) (hb : ∀ i, b i ≤ a i)
    (hJ : (univ \ J).card ≤ k)
    (hsum : ∑ i ∈ J, b i ≤ J.card + A + l)
    (hm : q * (k + A + l) < m) :
    (1 / (m : ℝ)) * ∑ i, (b i : ℝ) / (a i : ℝ) < 3 / (q : ℝ) := by
  have hqR : (32:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hq0 : (0:ℝ) < (q:ℝ) := by linarith
  have hmR : (q:ℝ) * ((k:ℝ) + (A:ℝ) + (l:ℝ)) < (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) < (m:ℝ) := by
    have hA : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
    have hl : (0:ℝ) ≤ (l:ℝ) := Nat.cast_nonneg l
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    nlinarith [mul_nonneg hq0.le (add_nonneg (add_nonneg hk hA) hl)]
  have hAl : (A:ℝ) + (l:ℝ) ≤ (q:ℝ) * ((A:ℝ) + (l:ℝ)) := by
    have hA : (0:ℝ) ≤ (A:ℝ) := Nat.cast_nonneg A
    have hl : (0:ℝ) ≤ (l:ℝ) := Nat.cast_nonneg l
    nlinarith [mul_nonneg (sub_nonneg.mpr hqR) (add_nonneg hA hl)]
  have hJsum : ((∑ i ∈ J, b i : ℕ) : ℝ) ≤ (J.card : ℝ) + (A:ℝ) + (l:ℝ) := by
    exact_mod_cast hsum
  have hJm0 : J.card ≤ m := by
    have := Finset.card_le_univ J
    simpa using this
  have hJm : (J.card : ℝ) ≤ (m:ℝ) := by exact_mod_cast hJm0
  have hUk : ((univ \ J).card : ℝ) ≤ (k:ℝ) := by exact_mod_cast hJ
  have hpos : ∀ i, (0:ℝ) < (a i : ℝ) := fun i => lt_of_lt_of_le hq0 (by exact_mod_cast ha i)
  have hterm : ∀ i, (q:ℝ) * ((b i:ℝ) / (a i:ℝ)) ≤ (if i ∈ J then (b i:ℝ) else (q:ℝ)) := by
    intro i
    have hai : (q:ℝ) ≤ (a i:ℝ) := by exact_mod_cast ha i
    have hbi : (b i:ℝ) ≤ (a i:ℝ) := by exact_mod_cast hb i
    have hb0 : (0:ℝ) ≤ (b i:ℝ) := Nat.cast_nonneg _
    have ha0 := hpos i
    split_ifs with h
    · rw [mul_div_assoc', div_le_iff₀ ha0]
      nlinarith [mul_le_mul_of_nonneg_left hai hb0]
    · have h1 : (b i:ℝ) / (a i:ℝ) ≤ 1 := by
        rw [div_le_one ha0]
        exact hbi
      nlinarith [mul_le_mul_of_nonneg_left h1 hq0.le]
  have hsplit : ∑ i, (q:ℝ) * ((b i:ℝ) / (a i:ℝ))
      = ∑ i ∈ univ \ J, (q:ℝ) * ((b i:ℝ) / (a i:ℝ)) + ∑ i ∈ J, (q:ℝ) * ((b i:ℝ) / (a i:ℝ)) :=
    (Finset.sum_sdiff (Finset.subset_univ J)).symm
  have hA' : ∑ i ∈ univ \ J, (q:ℝ) * ((b i:ℝ) / (a i:ℝ)) ≤ ∑ i ∈ univ \ J, (q:ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have := hterm i
    rw [if_neg (Finset.mem_sdiff.mp hi).2] at this
    exact this
  have hB' : ∑ i ∈ J, (q:ℝ) * ((b i:ℝ) / (a i:ℝ)) ≤ ∑ i ∈ J, (b i:ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have := hterm i
    rw [if_pos hi] at this
    exact this
  have hC : ∑ i ∈ univ \ J, (q:ℝ) = ((univ \ J).card : ℝ) * (q:ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hD : ((∑ i ∈ J, b i : ℕ) : ℝ) = ∑ i ∈ J, (b i:ℝ) := by
    push_cast
    rfl
  have hCk : ((univ \ J).card : ℝ) * (q:ℝ) ≤ (k:ℝ) * (q:ℝ) :=
    mul_le_mul_of_nonneg_right hUk hq0.le
  have hqS : (q:ℝ) * (∑ i, (b i:ℝ) / (a i:ℝ)) = ∑ i, (q:ℝ) * ((b i:ℝ) / (a i:ℝ)) := by
    rw [Finset.mul_sum]
  have hqS' : (q:ℝ) * (∑ i, (b i:ℝ) / (a i:ℝ))
      ≤ (k:ℝ) * (q:ℝ) + (J.card : ℝ) + (A:ℝ) + (l:ℝ) := by
    linarith [hqS, hsplit, hA', hB', hC, hD, hJsum, hCk]
  have hfin : (1 / (m:ℝ)) * ∑ i, (b i:ℝ) / (a i:ℝ) = (∑ i, (b i:ℝ) / (a i:ℝ)) / (m:ℝ) := by
    ring
  rw [hfin, div_lt_div_iff₀ hm0 hq0]
  nlinarith [hqS', hmR, hAl, hJm, hm0]






end SubexpDeletion

#print axioms SubexpDeletion.sampling_prob
