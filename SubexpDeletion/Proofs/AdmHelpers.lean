module

public import SubexpDeletion.AFD
public import SubexpDeletion.Forest

@[expose] public section

/-!
# Admissible models exist: general facts (prefix `adm`)

The crux of `coreAdmissible_exists` / `afdAdmissible_exists` is the existence
half of `thm:sparsify` (Kundu et al., *After ETH*, arXiv:2612.03668, Theorem 6.1
and Appendix B) for rank `d = 3` and `δ = 2^{-j}`. We follow Appendix B:

* `A = 2d/δ = 6 · 2^j`, thresholds `t_p = A^{4p}/12`, weights
  `w_s = A^{4-4s}/2`;
* a *flower* in a layer `L` (all sets of size `s`) is a nonempty `Z ⊆ L` whose
  full intersection `admCore Z` is nonempty and has fewer than `s` elements;
  its petal size is `s - |core|`;
* a layer is `c`-sparse (`admLS j c L s`) if every flower has fewer than
  `c · t_p` members (`c = 1`: sparse, `c = 2`: almost sparse);
* `τ(F)` is the largest `τ ≤ 3` such that the layers `2, …, τ` are almost
  sparse, and the measure is `μ(F) = h - Σ_{s ≤ τ} w_s |F_s|`;
* branching on an eligible flower `Z` (in the least non-sparse layer, with
  least petal size) gives the children `reduce(F ∪ {C})` and
  `reduce(F ∪ petals(Z))`, which decrease `μ` by `w_c/2` and `A^4/48`;
  `2^{-δ w_c/2} + 2^{-δ A^4/48} ≤ 1`.

This file holds the definitions and the general facts; the measure argument
is in `AdmMain.lean`.
-/

open Finset Algolean.Algorithms Cslib
open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

variable {σ : Type}

/-! ## Definitions -/

/-- `A = 2d/δ = 6 · 2^j`. -/
noncomputable def admA (j : ℕ) : ℝ := 6 * 2 ^ j

/-- The threshold `t_p = A^{4p}/12`. -/
noncomputable def admT (j p : ℕ) : ℝ := admA j ^ (4 * p) / 12

/-- The weight `w_s = 1/(2 A^{4(s-1)})`. -/
noncomputable def admW (j s : ℕ) : ℝ := 1 / (2 * admA j ^ (4 * (s - 1)))

/-- The layer of size `s`. -/
noncomputable def admLayer (F : Finset (Finset σ)) (s : ℕ) : Finset (Finset σ) :=
  F.filter (fun A => A.card = s)

/-- The full intersection of the members of `Z` (empty if `Z` is empty). -/
noncomputable def admCore (Z : Finset (Finset σ)) : Finset σ :=
  (Z.biUnion id).filter (fun x => ∀ A ∈ Z, x ∈ A)

/-- The petals `A \ C` of `Z`, where `C` is the core. -/
noncomputable def admPetals (Z : Finset (Finset σ)) : Finset (Finset σ) :=
  Z.image (fun A => A \ admCore Z)

/-- The layer `L` (of sets of size `s`) is `c`-sparse: every flower has fewer
than `c · t_p` members, `p` its petal size. -/
def admLS (j : ℕ) (c : ℝ) (L : Finset (Finset σ)) (s : ℕ) : Prop :=
  ∀ Z ⊆ L, Z.Nonempty → (admCore Z).Nonempty → (admCore Z).card < s →
    (Z.card : ℝ) < c * admT j (s - (admCore Z).card)

/-- Every layer is sparse. -/
def admSparse (j : ℕ) (F : Finset (Finset σ)) : Prop :=
  ∀ s, admLS j 1 (admLayer F s) s

/-- No member strictly contains another. -/
def admReduced (F : Finset (Finset σ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, B ⊆ A → B = A

/-- Remove every set that strictly contains another member. -/
noncomputable def admReduce (F : Finset (Finset σ)) : Finset (Finset σ) :=
  F.filter (fun A => ∀ B ∈ F, B ⊆ A → B = A)

/-- The incidence length `Σ |A|`. -/
def admInc (F : Finset (Finset σ)) : ℕ := ∑ A ∈ F, A.card

/-- `τ(F)`: `3` if layers 2 and 3 are almost sparse, `2` if only layer 2 is,
`1` otherwise. -/
noncomputable def admTau (j : ℕ) (F : Finset (Finset σ)) : ℕ :=
  if admLS j 2 (admLayer F 2) 2 then (if admLS j 2 (admLayer F 3) 3 then 3 else 2) else 1

/-- `Σ_{1 ≤ s ≤ m} w_s |F_s|`. -/
noncomputable def admWUpTo (j : ℕ) (F : Finset (Finset σ)) (m : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 m, admW j s * ((admLayer F s).card : ℝ)

/-- The measure `μ(F) = h - Σ_{s ≤ τ(F)} w_s |F_s|`. -/
noncomputable def admMu (j h : ℕ) (F : Finset (Finset σ)) : ℝ :=
  (h : ℝ) - admWUpTo j F (admTau j F)

/-- `SparsifyOut` with the bound on the number of families replaced by `b`. -/
def admOut (F : Finset (Finset σ)) (h j : ℕ) (b : ℝ)
    (Fs : List (Finset (Finset σ))) : Prop :=
  (Fs.length : ℝ) ≤ b ∧
  (∀ F' ∈ Fs, (∀ A ∈ F', A.card ≤ 3) ∧
    ∀ x : σ, (F'.filter (fun A => x ∈ A)).card ≤ 6 ^ 8 * 2 ^ (8 * j)) ∧
  (∀ X : Finset σ, X.card ≤ h → HitsAll X F → ∃ F' ∈ Fs, HitsAll X F') ∧
  (∀ F' ∈ Fs, ∀ X : Finset σ, HitsAll X F' → HitsAll X F) ∧
  (∀ F' ∈ Fs, ∀ A ∈ F', ∃ A₀ ∈ F, A ⊆ A₀)

theorem admSparsifyOut_iff (F : Finset (Finset σ)) (h j : ℕ)
    (Fs : List (Finset (Finset σ))) :
    SparsifyOut F h j Fs ↔ admOut F h j ((2 : ℝ) ^ ((h : ℝ) / 2 ^ j)) Fs :=
  Iff.rfl

/-! ## Arithmetic -/

/-- `A ≥ 6`, and `A ≥ 24` for `j ≥ 2`. -/
theorem admA_ge_six (j : ℕ) : 6 ≤ admA j := by
  unfold admA
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  linarith

theorem admA_pos (j : ℕ) : 0 < admA j := by
  have := admA_ge_six j
  linarith

/-- `t` is monotone. -/
theorem admT_mono (j : ℕ) {p q : ℕ} (hpq : p ≤ q) : admT j p ≤ admT j q := by
  unfold admT
  have h1 : (1 : ℝ) ≤ admA j := by linarith [admA_ge_six j]
  have := pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 4 hpq)
  linarith

/-- `t_p ≥ 2` for `p ≥ 1`. -/
theorem admT_ge_two (j p : ℕ) (hp : 1 ≤ p) : 2 ≤ admT j p := by
  have h1 := admT_mono j hp
  refine le_trans ?_ h1
  unfold admT
  have := admA_ge_six j
  have h4 : (6:ℝ)^4 ≤ admA j ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
  norm_num at h4 ⊢
  linarith

theorem admW_pos (j s : ℕ) : 0 < admW j s := by
  unfold admW
  have := admA_pos j
  positivity

-- proof of `admW_mul_T` by claude-haiku (fallback, compile round 4)
/-- `w_s · t_{s-k} = w_k / 12` for `1 ≤ k ≤ s`.
Proof: unfold; `4(s-1) = 4(s-k) + 4(k-1)`, so `A^{4(s-k)} / A^{4(s-1)} = 1/A^{4(k-1)}`;
`rw [pow_add]` and `field_simp`. -/
theorem admW_mul_T (j : ℕ) {k s : ℕ} (hk : 1 ≤ k) (hks : k ≤ s) :
    admW j s * admT j (s - k) = admW j k / 12 := by
  unfold admW admT
  have hA : admA j ≠ 0 := (admA_pos j).ne'
  have e : 4 * (s - 1) = 4 * (s - k) + 4 * (k - 1) := by omega
  rw [e, pow_add]
  have h1 : admA j ^ (4 * (s - k)) ≠ 0 := pow_ne_zero _ hA
  have h2 : admA j ^ (4 * (k - 1)) ≠ 0 := pow_ne_zero _ hA
  field_simp

-- proof of `admW_mul_T_self` by claude-haiku (fallback, compile round 2)
/-- `w_p · t_p = A^4 / 24` for `p ≥ 1`. Proof: as `admW_mul_T`, `4p = 4(p-1) + 4`. -/
theorem admW_mul_T_self (j : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    admW j p * admT j p = admA j ^ 4 / 24 := by
  unfold admW admT
  have hA : admA j ≠ 0 := (admA_pos j).ne'
  have e : 4 * p = 4 * (p - 1) + 4 := by omega
  rw [e, pow_add]
  have h1 : admA j ^ (4 * (p - 1)) ≠ 0 := pow_ne_zero _ hA
  field_simp
  norm_num

-- proof of `admFreq_arith` by claude-haiku (fallback, compile round 2); adapted to the
-- bound `6^8 · 2^{8j}` (2026-12-04)
/-- `1 + t_1 + t_2 ≤ 6^8 · 2^{8 j}`.
Proof: with `B = A^4 ≥ 1`, `1 + B/12 + B^2/12 ≤ B^2 = A^8` as `B ≥ 6^4`; and
`A^8 = 6^8 2^{8j}` (`mul_pow`, `pow_mul`). -/
theorem admFreq_arith (j : ℕ) :
    1 + admT j 1 + admT j 2 ≤ ((6 ^ 8 * 2 ^ (8 * j) : ℕ) : ℝ) := by
  have hcast : ((6 ^ 8 * 2 ^ (8 * j) : ℕ) : ℝ) = admA j ^ 8 := by
    unfold admA
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm j 8]
    norm_num
  rw [hcast]
  unfold admT
  have hA6 : 6 ≤ admA j := admA_ge_six j
  have hB : (6 : ℝ) ^ 4 ≤ admA j ^ 4 := pow_le_pow_left₀ (by norm_num) hA6 4
  have e8 : admA j ^ 8 = (admA j ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : admA j ^ (4 * 1) = admA j ^ 4 := by norm_num
  have e2 : admA j ^ (4 * 2) = (admA j ^ 4) ^ 2 := by rw [← pow_mul]
  rw [e8]
  simp only [e1, e2]
  generalize admA j ^ 4 = B at hB ⊢
  norm_num at hB
  nlinarith

-- proof of `admRpow_neg_le` by claude-haiku (fallback, compile round 1)
/-- For `0 ≤ u ≤ 1`, `2^{-u} ≤ 1 - u/3`.
Proof: `2^u = exp(u log 2) ≥ 1 + u log 2` (`Real.add_one_le_exp`), so
`2^{-u} ≤ 1/(1 + u log 2) ≤ 1 - u log 2 / 2` (as `u log 2 ≤ 1`), and
`log 2 > 2/3` (`Real.log_two_gt_d9`). -/
theorem admRpow_neg_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (2 : ℝ) ^ (-u) ≤ 1 - u / 3 := by
  have hL : (2:ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hLpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLle : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hexp : (2:ℝ) ^ u = Real.exp (u * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hP : 1 + u * Real.log 2 ≤ (2:ℝ) ^ u := by
    rw [hexp]
    linarith [Real.add_one_le_exp (u * Real.log 2)]
  have hpos : (0:ℝ) < (2:ℝ) ^ u := by positivity
  have hx1 : u * Real.log 2 ≤ 1 :=
    le_trans (mul_le_of_le_one_left hLpos hu1) hLle
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - u / 3 by linarith) (sub_nonneg.2 hP),
    mul_nonneg hu0 (sub_nonneg.2 hx1), mul_nonneg hu0 (sub_nonneg.2 hL.le)]

-- proof of `admTiny` by claude-haiku (fallback, compile round 1)
/-- The tiny term: for `j ≥ 2` and `1 ≤ c ≤ 2`,
`2^{-(A^4/48)/2^j} ≤ (w_c/2/2^j)/3`.
Proof: `w_c ≥ w_2 = 1/(2A^4)`, so the right side is at least
`1/(12 A^4 2^j) = 1/(12·6^4·2^{5j})`; the left side is `2^{-27·2^{3j}}`
(`A^4/48/2^j = 27 · 2^{3j}`). Use `2^{27·8^j} ≥ 12·6^4·2^{5j}`, e.g. via
`2^{27·8^j} ≥ 2^{14 + 5j}` and `12·6^4 ≤ 2^{14}`. -/
theorem admTiny (j c : ℕ) (hj : 2 ≤ j) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    (2 : ℝ) ^ (-(admA j ^ 4 / 48 / 2 ^ j)) ≤ admW j c / 2 / 2 ^ j / 3 := by
  have hA6 : 6 ≤ admA j := admA_ge_six j
  have hApos : 0 < admA j := admA_pos j
  have hq : (0:ℝ) < (2:ℝ) ^ j := by positivity
  have hkey : admA j ^ 4 / 48 / 2 ^ j = 27 * (8:ℝ) ^ j := by
    have h8 : (8:ℝ) ^ j = ((2:ℝ) ^ j) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    unfold admA
    rw [h8, div_div, div_eq_iff (by positivity)]
    ring
  have hcast : (27 * (8:ℝ) ^ j) = ((27 * 8 ^ j : ℕ) : ℝ) := by
    push_cast
    ring
  have hj : j < 8 ^ j := Nat.lt_pow_self (by norm_num)
  have hn : 14 + 5 * j ≤ 27 * 8 ^ j := by omega
  have hQ : 12 * admA j ^ 4 * (2:ℝ) ^ j ≤ (2:ℝ) ^ (27 * 8 ^ j) := by
    have hmono : (2:ℝ) ^ (14 + 5 * j) ≤ (2:ℝ) ^ (27 * 8 ^ j) :=
      pow_le_pow_right₀ (by norm_num) hn
    have hpow : (2:ℝ) ^ (14 + 5 * j) = 16384 * ((2:ℝ) ^ j) ^ 5 := by
      rw [pow_add, show 5 * j = j * 5 by ring, pow_mul]
      norm_num
    have hA4 : admA j ^ 4 = 1296 * ((2:ℝ) ^ j) ^ 4 := by
      unfold admA
      ring
    rw [hpow] at hmono
    rw [hA4]
    nlinarith [pow_nonneg hq.le 5]
  have hpos : (0:ℝ) < 12 * admA j ^ 4 * (2:ℝ) ^ j :=
    mul_pos (mul_pos (by norm_num) (pow_pos hApos 4)) hq
  have hL : ((2:ℝ) ^ (27 * 8 ^ j))⁻¹ ≤ 1 / (12 * admA j ^ 4 * (2:ℝ) ^ j) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hQ
  have hR : 1 / (12 * admA j ^ 4 * (2:ℝ) ^ j) ≤ admW j c / 2 / 2 ^ j / 3 := by
    have hA1 : (1:ℝ) ≤ admA j ^ 4 := one_le_pow₀ (by linarith)
    interval_cases c
    · rw [show admW j 1 = 1 / 2 by unfold admW; norm_num]
      calc 1 / (12 * admA j ^ 4 * (2:ℝ) ^ j) ≤ 1 / (12 * (2:ℝ) ^ j) :=
            one_div_le_one_div_of_le (by positivity)
              (by nlinarith [mul_nonneg (sub_nonneg.2 hA1) hq.le])
        _ = 1 / 2 / 2 / 2 ^ j / 3 := by ring
    · rw [show admW j 2 = 1 / (2 * admA j ^ 4) by unfold admW; norm_num]
      exact le_of_eq (by ring)
  rw [hkey, hcast, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  exact le_trans hL hR

/-- `w_c / 2 / 2^j ≤ 1` (in fact `≤ 1/16`). Proof: `w_c ≤ 1/2`, `2^j ≥ 1`. -/
theorem admWc_small (j c : ℕ) : admW j c / 2 / 2 ^ j ≤ 1 := by
  unfold admW
  have hA := admA_pos j
  have h1 : (1:ℝ) ≤ admA j ^ (4 * (c - 1)) := one_le_pow₀ (by linarith [admA_ge_six j])
  have h2 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  rw [div_div, div_le_one (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

-- proof of `admB7` by claude-haiku (fallback, compile round 2)
/-- Lemma B.7: if the children measures satisfy `μC ≤ μ - w_c/2` and
`μP ≤ μ - A^4/48`, then `2^{μC/2^j} + 2^{μP/2^j} ≤ 2^{μ/2^j}`.
Proof: by `Real.rpow_le_rpow_of_exponent_le` bound each term by
`2^{μ/2^j} · 2^{-u}` with `u = w_c/2/2^j` resp. `u' = A^4/48/2^j`
(`Real.rpow_add`); then `2^{-u} ≤ 1 - u/3` (`admRpow_neg_le`, `admWc_small`,
`admW_pos`) and `2^{-u'} ≤ u/3` (`admTiny`). -/
theorem admB7 (j c : ℕ) (hj : 2 ≤ j) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (μ μC μP : ℝ)
    (hC : μC ≤ μ - admW j c / 2) (hP : μP ≤ μ - admA j ^ 4 / 48) :
    (2 : ℝ) ^ (μC / 2 ^ j) + (2 : ℝ) ^ (μP / 2 ^ j) ≤ (2 : ℝ) ^ (μ / 2 ^ j) := by
  have hq : (0:ℝ) < (2:ℝ) ^ j := by positivity
  have hq1 : (1:ℝ) ≤ (2:ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hApos : 0 < admA j := admA_pos j
  have hA6 : 6 ≤ admA j := admA_ge_six j
  have hX : 0 ≤ (2:ℝ) ^ (μ / 2 ^ j) := by positivity
  have hw : admW j c ≤ 1 := by
    unfold admW
    have h1 : (1:ℝ) ≤ admA j ^ (4 * (c - 1)) := one_le_pow₀ (by linarith)
    have h2 : (0:ℝ) < admA j ^ (4 * (c - 1)) := pow_pos hApos _
    rw [div_le_one (by linarith)]
    linarith
  have hu : 0 ≤ admW j c / 2 / 2 ^ j :=
    div_nonneg (div_nonneg (admW_pos j c).le (by norm_num)) hq.le
  have hu1 : admW j c / 2 / 2 ^ j ≤ 1 := by
    have h0 : 0 ≤ admW j c / 2 := div_nonneg (admW_pos j c).le (by norm_num)
    have := div_le_self h0 hq1
    linarith
  have h1 : (2:ℝ) ^ (μC / 2 ^ j) ≤ (2:ℝ) ^ (μ / 2 ^ j) * (2:ℝ) ^ (-(admW j c / 2 / 2 ^ j)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h' : μC / 2 ^ j ≤ (μ - admW j c / 2) / 2 ^ j := by gcongr
    have e : (μ - admW j c / 2) / 2 ^ j = μ / 2 ^ j + -(admW j c / 2 / 2 ^ j) := by ring
    linarith
  have h2 : (2:ℝ) ^ (μP / 2 ^ j) ≤ (2:ℝ) ^ (μ / 2 ^ j) * (2:ℝ) ^ (-(admA j ^ 4 / 48 / 2 ^ j)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h' : μP / 2 ^ j ≤ (μ - admA j ^ 4 / 48) / 2 ^ j := by gcongr
    have e : (μ - admA j ^ 4 / 48) / 2 ^ j = μ / 2 ^ j + -(admA j ^ 4 / 48 / 2 ^ j) := by ring
    linarith
  have hR1 : (2:ℝ) ^ (-(admW j c / 2 / 2 ^ j)) ≤ 1 - (admW j c / 2 / 2 ^ j) / 3 :=
    admRpow_neg_le _ hu hu1
  have hR2 : (2:ℝ) ^ (-(admA j ^ 4 / 48 / 2 ^ j)) ≤ admW j c / 2 / 2 ^ j / 3 :=
    admTiny j c hj hc1 hc2
  have h3 := mul_le_mul_of_nonneg_left hR1 hX
  have h4 := mul_le_mul_of_nonneg_left hR2 hX
  linarith

-- proof of `admSum_gain` by claude-haiku (fallback, compile round 1)
/-- Summing per-layer gains over `1 ≤ s ≤ m ≤ 3`: if every term gains `e` at
`s = k` and loses at most `c` for `s > k`, the sum gains `e - 2c`.
Proof: `interval_cases m <;> interval_cases k`, expand `Finset.sum_Icc` /
`Finset.Icc` by `decide`/`simp`, and `linarith` with the per-term bounds. -/
theorem admSum_gain (a b : ℕ → ℝ) (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hm : m ≤ 3)
    (e c : ℝ) (hc : 0 ≤ c)
    (hlay : ∀ s ∈ Icc 1 m, b s + (if s = k then e else 0) - (if k < s then c else 0) ≤ a s) :
    (∑ s ∈ Icc 1 m, b s) + e - 2 * c ≤ ∑ s ∈ Icc 1 m, a s := by
  have hm1 : 1 ≤ m := le_trans hk1 hkm
  have h1 := hlay 1
  have h2 := hlay 2
  have h3 := hlay 3
  have I1 : Icc 1 1 = {1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  have I2 : Icc 1 2 = {1, 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have I3 : Icc 1 3 = {1, 2, 3} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  interval_cases m <;> interval_cases k <;> simp only [I1, I2, I3] <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton] at h1 h2 h3 ⊢ <;> linarith

/-! ## Layers and cores -/

@[simp] theorem admMem_layer {F : Finset (Finset σ)} {s : ℕ} {A : Finset σ} :
    A ∈ admLayer F s ↔ A ∈ F ∧ A.card = s := by
  unfold admLayer
  exact Finset.mem_filter

theorem admLayer_subset (F : Finset (Finset σ)) (s : ℕ) : admLayer F s ⊆ F :=
  Finset.filter_subset _ _

theorem admCore_subset {Z : Finset (Finset σ)} {A : Finset σ} (hA : A ∈ Z) :
    admCore Z ⊆ A := by
  intro x hx
  unfold admCore at hx
  exact (Finset.mem_filter.1 hx).2 A hA

theorem admSubset_core {Z : Finset (Finset σ)} {S : Finset σ} (hZ : Z.Nonempty)
    (hS : ∀ A ∈ Z, S ⊆ A) : S ⊆ admCore Z := by
  intro x hx
  obtain ⟨A, hA⟩ := hZ
  unfold admCore
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨A, hA, hS A hA hx⟩, fun B hB => hS B hB hx⟩

/-- Two or more distinct sets of size `s`: the core has fewer than `s` elements.
Proof: pick `A ≠ B` in `Z`; `core ⊆ A ∩ B`; if `|core| = s` then
`core = A` and `core = B` (`Finset.eq_of_subset_of_card_le`). -/
theorem admCore_card_lt {Z : Finset (Finset σ)} {s : ℕ} (hs : ∀ A ∈ Z, A.card = s)
    (h2 : 2 ≤ Z.card) : (admCore Z).card < s := by
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 h2
  by_contra hc
  push Not at hc
  have e1 : admCore Z = A := Finset.eq_of_subset_of_card_le (admCore_subset hA) (by rw [hs A hA]; exact hc)
  have e2 : admCore Z = B := Finset.eq_of_subset_of_card_le (admCore_subset hB) (by rw [hs B hB]; exact hc)
  exact hAB (e1.symm.trans e2)

/-! ## Sparse layers -/

theorem admLS_mono_c {j : ℕ} {c c' : ℝ} (hcc : c ≤ c') {L : Finset (Finset σ)} {s : ℕ}
    (h : admLS j c L s) : admLS j c' L s := by
  intro Z hZ hne hcne hlt
  have h1 := h Z hZ hne hcne hlt
  have h2 : 0 ≤ admT j (s - (admCore Z).card) := by
    unfold admT; have := admA_pos j; positivity
  nlinarith

theorem admLS_subset {j : ℕ} {c : ℝ} {L L' : Finset (Finset σ)} {s : ℕ} (hL : L' ⊆ L)
    (h : admLS j c L s) : admLS j c L' s :=
  fun Z hZ => h Z (hZ.trans hL)

/-- The singleton layer has no flowers. -/
theorem admLS_one (j : ℕ) (c : ℝ) (L : Finset (Finset σ)) : admLS j c L 1 := by
  intro Z _ _ hcne hlt
  have : (admCore Z).card = 0 := by omega
  rw [Finset.card_eq_zero] at this
  rw [this] at hcne
  exact absurd hcne Finset.not_nonempty_empty

/-- Layers of size `0` have no flowers. -/
theorem admLS_zero (j : ℕ) (c : ℝ) (L : Finset (Finset σ)) : admLS j c L 0 := by
  intro Z _ _ _ hlt
  omega

/-- Star bound: in a `c`-sparse layer of `s`-sets, fewer than `c · t_{s-|S|}`
sets contain a nonempty `S` with `|S| < s`.
Proof: let `Z = L.filter (S ⊆ ·)`. If `|Z| ≤ 1`: `1 < 2 ≤ t ≤ c·t`
(`admT_ge_two`). Else `S ⊆ core Z` (`admSubset_core`), so the core is
nonempty, `|core| < s` (`admCore_card_lt`), `h` gives
`|Z| < c·t_{s-|core|} ≤ c·t_{s-|S|}` (`admT_mono`, as `s - |core| ≤ s - |S|`). -/
theorem admStar {j : ℕ} {c : ℝ} (hc : 1 ≤ c) {L : Finset (Finset σ)} {s : ℕ}
    (h : admLS j c L s) (hL : ∀ A ∈ L, A.card = s) {S : Finset σ} (hS : S.Nonempty)
    (hSs : S.card < s) :
    ((L.filter (fun A => S ⊆ A)).card : ℝ) < c * admT j (s - S.card) := by
  set Z := L.filter (fun A => S ⊆ A) with hZdef
  have ht := admT_ge_two j (s - S.card) (by omega)
  by_cases h2 : Z.card ≤ 1
  · have : (Z.card : ℝ) ≤ 1 := by exact_mod_cast h2
    nlinarith
  · push Not at h2
    have hZL : Z ⊆ L := Finset.filter_subset _ _
    have hZne : Z.Nonempty := Finset.card_pos.1 (by omega)
    have hsub : S ⊆ admCore Z :=
      admSubset_core hZne (fun A hA => (Finset.mem_filter.1 hA).2)
    have hlt := admCore_card_lt (fun A hA => hL A (hZL hA)) (by omega)
    have hcne : (admCore Z).Nonempty := hS.mono hsub
    have h1 := h Z hZL hZne hcne hlt
    have hcard := Finset.card_le_card hsub
    have hm := admT_mono j (show s - (admCore Z).card ≤ s - S.card by omega)
    nlinarith

/-- Adding one `s`-set to a sparse layer gives an almost sparse layer.
Proof: for a flower `Z ⊆ insert C L` with core `K`, `Z.erase C ⊆ L.filter (K ⊆ ·)`
(`admCore_subset`), so by `admStar` (`c = 1`, `S = K`) `|Z.erase C| < t`, hence
`|Z| ≤ |Z.erase C| + 1 < t + 1 ≤ 2t` (`admT_ge_two`). -/
theorem admLS_insert {j : ℕ} {L : Finset (Finset σ)} {s : ℕ} (h : admLS j 1 L s)
    (hL : ∀ A ∈ L, A.card = s) (C : Finset σ) : admLS j 2 (insert C L) s := by
  intro Z hZ hne hcne hlt
  have hsub : Z.erase C ⊆ L.filter (fun A => admCore Z ⊆ A) := by
    intro A hA
    have hA' := Finset.mem_erase.1 hA
    have hAL : A ∈ L := by
      rcases Finset.mem_insert.1 (hZ hA'.2) with h | h
      · exact absurd h hA'.1
      · exact h
    exact Finset.mem_filter.2 ⟨hAL, admCore_subset hA'.2⟩
  have hst := admStar (le_refl (1:ℝ)) h hL hcne hlt
  have h1 : ((Z.erase C).card : ℝ) < admT j (s - (admCore Z).card) := by
    have := Finset.card_le_card hsub
    have : ((Z.erase C).card : ℝ) ≤ (L.filter (fun A => admCore Z ⊆ A)).card := by
      exact_mod_cast this
    linarith
  have h2 : Z.card ≤ (Z.erase C).card + 1 := by have := Finset.pred_card_le_card_erase (s := Z) (a := C); omega
  have h2' : (Z.card : ℝ) ≤ (Z.erase C).card + 1 := by exact_mod_cast h2
  have ht := admT_ge_two j (s - (admCore Z).card) (by omega)
  linarith

-- proof of `admLS_petal` by claude-haiku (fallback, compile round 2)
/-- Figure 21 of Kundu et al.: adding the petals of the chosen flower to the
sparse petal layer keeps it almost sparse.

Setting: `Z ⊆ Ls` is a flower of `s`-sets with nonempty core `C` and petal size
`p = s - |C|`; `Lp` is a sparse layer of `p`-sets; every flower of `Ls` with
petal size `< p` has fewer than `t` (of its petal size) members.

Proof: let `Z' ⊆ Lp ∪ petals Z` be a flower with core `K` (nonempty, `|K| < p`)
and `q' = p - |K|`; suppose `|Z'| ≥ 2 t_{q'}`. Old members lie in
`Lp.filter (K ⊆ ·)`, fewer than `t_{q'}` (`admStar`), so the new part
`N = Z'.filter (· ∈ petals Z)` has at least `t_{q'}` (≥ 2) members. Then
`Y = N.image (C ∪ ·) ⊆ Z` has `|Y| = |N|` (petals are disjoint from `C`),
core `⊇ C ∪ K` (disjoint), so `|core Y| ≥ |C| + |K|` and petal size
`s - |core Y| ≤ q' < p`, and `|core Y| < s` (`admCore_card_lt`).
`hmin` gives `|Y| < t_{s - |core Y|} ≤ t_{q'}` (`admT_mono`), contradiction. -/
theorem admLS_petal {j : ℕ} {Ls Lp Z : Finset (Finset σ)} {s : ℕ}
    (hLs : ∀ A ∈ Ls, A.card = s) (hZ : Z ⊆ Ls) (hZne : Z.Nonempty)
    (hC : (admCore Z).Nonempty) (hCs : (admCore Z).card < s)
    (hLp : ∀ A ∈ Lp, A.card = s - (admCore Z).card)
    (hsp : admLS j 1 Lp (s - (admCore Z).card))
    (hmin : ∀ Z' ⊆ Ls, Z'.Nonempty → (admCore Z').Nonempty → (admCore Z').card < s →
      s - (admCore Z').card < s - (admCore Z).card →
      (Z'.card : ℝ) < admT j (s - (admCore Z').card)) :
    admLS j 2 (Lp ∪ admPetals Z) (s - (admCore Z).card) := by
  unfold admLS
  set C := admCore Z with hCdef
  set p := s - C.card with hpdef
  intro Z' hZ' hne hKne hKlt
  set K := admCore Z' with hKdef
  have hKsub : ∀ A ∈ Z', K ⊆ A := fun A hA => admCore_subset hA
  have hKpos : 1 ≤ K.card := Finset.card_pos.2 hKne
  have hq1 : 1 ≤ p - K.card := by omega
  set O := Z'.filter (fun A => A ∈ Lp) with hOdef
  set N := Z'.filter (fun A => A ∉ Lp) with hNdef
  have hcov : Z'.card ≤ O.card + N.card := by
    have hsub : Z' ⊆ O ∪ N := by
      intro A hA
      by_cases hAL : A ∈ Lp
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hA, hAL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hA, hAL⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hOsub : O ⊆ Lp.filter (fun A => K ⊆ A) := by
    intro A hA
    obtain ⟨hA', hAL⟩ := Finset.mem_filter.1 hA
    exact Finset.mem_filter.2 ⟨hAL, hKsub A hA'⟩
  have hO : (O.card : ℝ) < admT j (p - K.card) := by
    have hstar := admStar (j := j) (c := 1) le_rfl hsp hLp hKne hKlt
    have hc : O.card ≤ (Lp.filter (fun A => K ⊆ A)).card := Finset.card_le_card hOsub
    have hcR : (O.card : ℝ) ≤ ((Lp.filter (fun A => K ⊆ A)).card : ℝ) := by exact_mod_cast hc
    linarith
  by_contra hcon
  rw [not_lt] at hcon
  have hcovR : (Z'.card : ℝ) ≤ (O.card : ℝ) + (N.card : ℝ) := by exact_mod_cast hcov
  have hN : admT j (p - K.card) < (N.card : ℝ) := by linarith
  have ht2 : 2 ≤ admT j (p - K.card) := admT_ge_two j _ hq1
  have hN2' : (2:ℝ) < N.card := by linarith
  have hN2 : 2 < N.card := by exact_mod_cast hN2'
  set Y := Z.filter (fun A => A \ C ∈ N) with hYdef
  have hYsub : Y ⊆ Z := Finset.filter_subset _ _
  have hPN : ∀ P ∈ N, ∃ A ∈ Z, A \ C = P := by
    intro P hP
    have hPZ : P ∈ Z' := (Finset.mem_filter.1 hP).1
    have hPnot : P ∉ Lp := (Finset.mem_filter.1 hP).2
    have hPL := hZ' hPZ
    rcases Finset.mem_union.1 hPL with h | h
    · exact absurd h hPnot
    · unfold admPetals at h
      obtain ⟨A, hA, hAeq⟩ := Finset.mem_image.1 h
      exact ⟨A, hA, hAeq⟩
  have hNY : N ⊆ Y.image (fun A => A \ C) := by
    intro P hP
    obtain ⟨A, hA, hAeq⟩ := hPN P hP
    refine Finset.mem_image.2 ⟨A, Finset.mem_filter.2 ⟨hA, ?_⟩, hAeq⟩
    rw [hAeq]
    exact hP
  have hYcard : N.card ≤ Y.card := le_trans (Finset.card_le_card hNY) Finset.card_image_le
  have hYR : (N.card : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hYcard
  have hY2 : 2 ≤ Y.card := by omega
  obtain ⟨A0, hA0⟩ : Y.Nonempty := Finset.card_pos.1 (by omega)
  have hYs : ∀ A ∈ Y, A.card = s := fun A hA => hLs A (hZ (Finset.mem_filter.1 hA).1)
  have hKP : ∀ A ∈ Y, K ⊆ A \ C := fun A hA =>
    hKsub _ (Finset.mem_filter.1 (Finset.mem_filter.1 hA).2).1
  have hCY : C ∪ K ⊆ admCore Y := by
    apply admSubset_core ⟨A0, hA0⟩
    intro A hA
    exact Finset.union_subset (admCore_subset (Finset.mem_filter.1 hA).1)
      ((hKP A hA).trans Finset.sdiff_subset)
  have hdis : Disjoint C K := Finset.disjoint_left.2 (fun x hxC hxK => by
    exact (Finset.mem_sdiff.1 (hKP A0 hA0 hxK)).2 hxC)
  have hI : C ∩ K = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hdis
  have hU := Finset.card_union_add_card_inter C K
  rw [hI, Finset.card_empty] at hU
  have hcy := Finset.card_le_card hCY
  have hCYlt : (admCore Y).card < s := admCore_card_lt hYs hY2
  have hCYne : (admCore Y).Nonempty := Finset.card_pos.1 (by omega)
  have hmin' := hmin Y (hYsub.trans hZ) ⟨A0, hA0⟩ hCYne hCYlt (by omega)
  have hmono := admT_mono j (show s - (admCore Y).card ≤ p - K.card by omega)
  linarith

/-! ## Petals -/

/-- Petals have size `s - |C|`. Proof: `Finset.card_sdiff` with `admCore_subset`. -/
theorem admPetal_card {Z : Finset (Finset σ)} {s : ℕ} (hs : ∀ A ∈ Z, A.card = s)
    {P : Finset σ} (hP : P ∈ admPetals Z) : P.card = s - (admCore Z).card := by
  unfold admPetals at hP
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hP
  rw [Finset.card_sdiff_of_subset (admCore_subset hA), hs A hA]

/-- There are as many petals as members. Proof: `Finset.card_image_of_injOn`;
`A = core ∪ (A \ core)` (`Finset.union_sdiff_of_subset`, `admCore_subset`). -/
theorem admPetals_card (Z : Finset (Finset σ)) : (admPetals Z).card = Z.card := by
  unfold admPetals
  apply Finset.card_image_of_injOn
  intro A hA B hB hAB
  have hA' := Finset.union_sdiff_of_subset (admCore_subset (Finset.mem_coe.1 hA))
  have hB' := Finset.union_sdiff_of_subset (admCore_subset (Finset.mem_coe.1 hB))
  simp only at hAB
  rw [← hA', ← hB', hAB]

/-- Every petal lies in a member of `Z`. -/
theorem admPetal_sub {Z : Finset (Finset σ)} {P : Finset σ} (hP : P ∈ admPetals Z) :
    ∃ A ∈ Z, P ⊆ A := by
  unfold admPetals at hP
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hP
  exact ⟨A, hA, Finset.sdiff_subset⟩

/-! ## Reduction -/

theorem admReduce_subset (F : Finset (Finset σ)) : admReduce F ⊆ F :=
  Finset.filter_subset _ _

theorem admMem_reduce {F : Finset (Finset σ)} {A : Finset σ} :
    A ∈ admReduce F ↔ A ∈ F ∧ ∀ B ∈ F, B ⊆ A → B = A := by
  unfold admReduce
  exact Finset.mem_filter

theorem admReduce_reduced (F : Finset (Finset σ)) : admReduced (admReduce F) := by
  intro A hA B hB hBA
  exact (admMem_reduce.1 hA).2 B (admReduce_subset F hB) hBA

/-- Every member contains a member of the reduction. Proof: strong induction
on `A.card`: if `A ∉ admReduce F`, some `B ∈ F`, `B ⊆ A`, `B ≠ A` has smaller
card. (Or `Finset.exists_minimal` on `F.filter (· ⊆ A)`.) -/
theorem admExists_sub_reduce {F : Finset (Finset σ)} {A : Finset σ} (hA : A ∈ F) :
    ∃ B ∈ admReduce F, B ⊆ A := by
  induction' hn : A.card using Nat.strong_induction_on with n ih generalizing A
  by_cases hr : A ∈ admReduce F
  · exact ⟨A, hr, subset_refl A⟩
  · rw [admMem_reduce] at hr
    push Not at hr
    obtain ⟨B, hB, hBA, hne⟩ := hr hA
    have hlt : B.card < n := hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hBA, hne⟩)
    obtain ⟨C, hC, hCB⟩ := ih B.card hlt hB rfl
    exact ⟨C, hC, hCB.trans hBA⟩

theorem admHits_reduce (X : Finset σ) (F : Finset (Finset σ)) :
    HitsAll X (admReduce F) ↔ HitsAll X F := by
  constructor
  · intro h A hA
    obtain ⟨B, hB, hBA⟩ := admExists_sub_reduce hA
    obtain ⟨y, hy, hyX⟩ := h B hB
    exact ⟨y, hBA hy, hyX⟩
  · intro h A hA
    exact h A (admReduce_subset F hA)

theorem admReduce_rank {F : Finset (Finset σ)} (h : ∀ A ∈ F, A.card ≤ 3) :
    ∀ A ∈ admReduce F, A.card ≤ 3 :=
  fun A hA => h A (admReduce_subset F hA)

/-- A member of a reduced `F` removed from `reduce(F ∪ Q)` strictly contains a
member of `Q`. -/
theorem admRemoved {F Q : Finset (Finset σ)} (hF : admReduced F) {A : Finset σ}
    (hA : A ∈ F) (hAr : A ∉ admReduce (F ∪ Q)) : ∃ S ∈ Q, S ⊆ A ∧ S ≠ A := by
  rw [admMem_reduce] at hAr
  push Not at hAr
  obtain ⟨B, hB, hBA, hne⟩ := hAr (Finset.mem_union_left _ hA)
  rcases Finset.mem_union.1 hB with h | h
  · exact absurd (hF A hA B h hBA) hne
  · exact ⟨B, h, hBA, hne⟩

/-- Layers below `k` are unchanged when `k`-sets are added. -/
theorem admLayer_reduce_lt {F Q : Finset (Finset σ)} (hF : admReduced F) {k s : ℕ}
    (hQ : ∀ S ∈ Q, S.card = k) (hs : s < k) :
    admLayer (admReduce (F ∪ Q)) s = admLayer F s := by
  ext A
  simp only [admMem_layer, admMem_reduce, Finset.mem_union]
  constructor
  · rintro ⟨⟨h | h, _⟩, hc⟩
    · exact ⟨h, hc⟩
    · exact absurd (hQ A h) (by omega)
  · rintro ⟨h, hc⟩
    refine ⟨⟨Or.inl h, fun B hB hBA => ?_⟩, hc⟩
    rcases hB with hB | hB
    · exact hF A h B hB hBA
    · have := Finset.card_le_card hBA
      rw [hQ B hB] at this; omega

/-- Layer `k` becomes `F_k ∪ Q`, if no member of `F` lies in a member of `Q`. -/
theorem admLayer_reduce_eq {F Q : Finset (Finset σ)} (hF : admReduced F) {k : ℕ}
    (hQ : ∀ S ∈ Q, S.card = k) (hnew : ∀ B ∈ F, ∀ S ∈ Q, ¬ B ⊆ S) :
    admLayer (admReduce (F ∪ Q)) k = admLayer F k ∪ Q := by
  ext A
  simp only [admMem_layer, admMem_reduce, Finset.mem_union]
  constructor
  · rintro ⟨⟨h | h, _⟩, hc⟩
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr h
  · rintro (⟨h, hc⟩ | h)
    · refine ⟨⟨Or.inl h, fun B hB hBA => ?_⟩, hc⟩
      rcases hB with hB | hB
      · exact hF A h B hB hBA
      · exact Finset.eq_of_subset_of_card_le hBA (by rw [hc, hQ B hB])
    · refine ⟨⟨Or.inr h, fun B hB hBA => ?_⟩, hQ A h⟩
      rcases hB with hB | hB
      · exact absurd hBA (hnew B hB A h)
      · exact Finset.eq_of_subset_of_card_le hBA (by rw [hQ A h, hQ B hB])

/-- Layers above `k` only lose sets. -/
theorem admLayer_reduce_gt {F Q : Finset (Finset σ)} {k s : ℕ}
    (hQ : ∀ S ∈ Q, S.card = k) (hs : k < s) :
    admLayer (admReduce (F ∪ Q)) s ⊆ admLayer F s := by
  intro A hA
  rw [admMem_layer] at hA ⊢
  rcases Finset.mem_union.1 (admReduce_subset _ hA.1) with h | h
  · exact ⟨h, hA.2⟩
  · exact absurd (hQ A h) (by omega)

/-- `Q` and `F` are disjoint if no member of `F` lies in a member of `Q`. -/
theorem admDisjoint_new {F Q : Finset (Finset σ)} (hnew : ∀ B ∈ F, ∀ S ∈ Q, ¬ B ⊆ S) :
    Disjoint F Q := by
  rw [Finset.disjoint_left]
  intro A hA hAQ
  exact hnew A hA A hAQ (subset_refl A)

/-! ## Incidence length -/

-- proof of `admInc_reduce_lt` by claude-haiku (fallback, compile round 1)
/-- If every member of the nonempty `Z ⊆ F` strictly contains a member of `Q`
and `Q` has smaller incidence length than `Z`, then `reduce(F ∪ Q)` has smaller
incidence length than `F`.
Proof: `reduce(F ∪ Q) ⊆ (F \ Z) ∪ Q` (members of `Z` are removed), so
`inc ≤ inc(F \ Z) + inc Q < inc(F \ Z) + inc Z = inc F`
(`Finset.sum_union_le`-style bound, `Finset.sum_sdiff`). -/
theorem admInc_reduce_lt {F Z Q : Finset (Finset σ)} (hZF : Z ⊆ F)
    (hZQ : ∀ A ∈ Z, ∃ S ∈ Q, S ⊆ A ∧ S ≠ A) (hlt : admInc Q < admInc Z) :
    admInc (admReduce (F ∪ Q)) < admInc F := by
  unfold admInc at hlt ⊢
  have hsub : admReduce (F ∪ Q) ⊆ (F \ Z) ∪ Q := by
    intro A hA
    have hAFQ : A ∈ F ∪ Q := admReduce_subset (F ∪ Q) hA
    have hcond : ∀ B ∈ F ∪ Q, B ⊆ A → B = A := by
      unfold admReduce at hA
      exact (Finset.mem_filter.1 hA).2
    by_cases hAZ : A ∈ Z
    · exfalso
      obtain ⟨S, hSQ, hSA, hSne⟩ := hZQ A hAZ
      exact hSne (hcond S (Finset.mem_union_right _ hSQ) hSA)
    · rcases Finset.mem_union.1 hAFQ with hAF | hAQ
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hAF, hAZ⟩)
      · exact Finset.mem_union_right _ hAQ
  have hle : ∑ A ∈ admReduce (F ∪ Q), A.card ≤ ∑ A ∈ (F \ Z) ∪ Q, A.card :=
    Finset.sum_le_sum_of_subset hsub
  have hui : ∑ A ∈ (F \ Z) ∪ Q, A.card + ∑ A ∈ (F \ Z) ∩ Q, A.card
      = ∑ A ∈ F \ Z, A.card + ∑ A ∈ Q, A.card := Finset.sum_union_inter
  have hsd : ∑ A ∈ F \ Z, A.card + ∑ A ∈ Z, A.card = ∑ A ∈ F, A.card :=
    Finset.sum_sdiff hZF
  omega

/-! ## Hitting sets -/

theorem admHits_union_left {X : Finset σ} {F Q : Finset (Finset σ)}
    (h : HitsAll X (F ∪ Q)) : HitsAll X F :=
  fun A hA => h A (Finset.mem_union_left _ hA)

/-- Every hitting set of `F` meets the core of `Z ⊆ F` or every petal.
Proof: if `X` meets `C`, it hits `F ∪ {C}`; otherwise for a petal `A \ C`,
`X` meets `A` at some `y ∉ C`, so `y ∈ A \ C`. -/
theorem admHits_split {X : Finset σ} {F Z : Finset (Finset σ)} (hZF : Z ⊆ F)
    (h : HitsAll X F) :
    HitsAll X (F ∪ {admCore Z}) ∨ HitsAll X (F ∪ admPetals Z) := by
  by_cases hC : ∃ y ∈ admCore Z, y ∈ X
  · left
    intro A hA
    rcases Finset.mem_union.1 hA with hA | hA
    · exact h A hA
    · rw [Finset.mem_singleton] at hA; subst hA; exact hC
  · right
    push Not at hC
    intro A hA
    rcases Finset.mem_union.1 hA with hA | hA
    · exact h A hA
    · unfold admPetals at hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨y, hy, hyX⟩ := h B (hZF hB)
      exact ⟨y, Finset.mem_sdiff.2 ⟨hy, fun hyC => hC y hyC hyX⟩, hyX⟩

/-! ## Outputs -/

theorem admOut_nil {F : Finset (Finset σ)} {h j : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hno : ∀ X : Finset σ, X.card ≤ h → ¬ HitsAll X F) : admOut F h j b [] := by
  refine ⟨by simpa using hb, by simp, ?_, by simp, by simp⟩
  intro X hX hH
  exact absurd hH (hno X hX)

-- proof of `admFreq` by claude-haiku (fallback, compile round 1)
/-- A sparse family of rank 3 has frequency at most `6^8 · 2^{8j}`.
Proof: split `F.filter (x ∈ ·)` by card (`1`, `2`, `3`; card `0` impossible,
card `> 3` excluded). Card 1: only `{x}`, at most one. Card 2 and 3: `admStar`
with `S = {x}` (`c = 1`) on the layer, `< t_1` and `< t_2`. Conclude with
`admFreq_arith` and casts. -/
theorem admFreq {j : ℕ} {F : Finset (Finset σ)} (hsp : admSparse j F)
    (hr : ∀ A ∈ F, A.card ≤ 3) (x : σ) :
    (F.filter (fun A => x ∈ A)).card ≤ 6 ^ 8 * 2 ^ (8 * j) := by
  unfold admSparse at hsp
  have hA1 : (F.filter (fun A => x ∈ A ∧ A.card = 1)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro A hA B hB
    obtain ⟨-, hxA, hAc⟩ := Finset.mem_filter.1 hA
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hAc
    obtain ⟨-, hxB, hBc⟩ := Finset.mem_filter.1 hB
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hBc
    rw [Finset.mem_singleton] at hxA hxB
    rw [← hxA, ← hxB]
  have hcov : F.filter (fun A => x ∈ A) ⊆
      (F.filter (fun A => x ∈ A ∧ A.card = 1)) ∪
        ((admLayer F 2).filter (fun A => {x} ⊆ A)) ∪
        ((admLayer F 3).filter (fun A => {x} ⊆ A)) := by
    intro A hA
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.1 hA
    have hc := hr A hAF
    have hpos : 0 < A.card := Finset.card_pos.2 ⟨x, hxA⟩
    have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases hcases with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hAF, hxA, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(by unfold admLayer; exact Finset.mem_filter.2 ⟨hAF, h⟩),
          Finset.singleton_subset_iff.2 hxA⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(by unfold admLayer; exact Finset.mem_filter.2 ⟨hAF, h⟩),
          Finset.singleton_subset_iff.2 hxA⟩)
  have hcard : (F.filter (fun A => x ∈ A)).card ≤
      (F.filter (fun A => x ∈ A ∧ A.card = 1)).card +
        ((admLayer F 2).filter (fun A => {x} ⊆ A)).card +
        ((admLayer F 3).filter (fun A => {x} ⊆ A)).card :=
    le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 : (((admLayer F 2).filter (fun A => {x} ⊆ A)).card : ℝ) < admT j 1 := by
    have hst := admStar (j := j) (c := 1) le_rfl (hsp 2)
      (fun A hA => by unfold admLayer at hA; exact (Finset.mem_filter.1 hA).2)
      (S := {x}) (Finset.singleton_nonempty x) (by simp)
    simpa using hst
  have h3 : (((admLayer F 3).filter (fun A => {x} ⊆ A)).card : ℝ) < admT j 2 := by
    have hst := admStar (j := j) (c := 1) le_rfl (hsp 3)
      (fun A hA => by unfold admLayer at hA; exact (Finset.mem_filter.1 hA).2)
      (S := {x}) (Finset.singleton_nonempty x) (by simp)
    simpa using hst
  have hA1R : ((F.filter (fun A => x ∈ A ∧ A.card = 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast hA1
  have hcardR := (Nat.cast_le (α := ℝ)).2 hcard
  push_cast at hcardR
  have harith := admFreq_arith j
  have hR : ((F.filter (fun A => x ∈ A)).card : ℝ) ≤ ((6 ^ 8 * 2 ^ (8 * j) : ℕ) : ℝ) := by
    linarith
  exact Nat.cast_le.1 hR

theorem admOut_single {F : Finset (Finset σ)} {h j : ℕ} {b : ℝ} (hb : 1 ≤ b)
    (hsp : admSparse j F) (hr : ∀ A ∈ F, A.card ≤ 3) : admOut F h j b [F] := by
  refine ⟨by simpa using hb, ?_, ?_, ?_, ?_⟩
  · intro F' hF'
    rw [List.mem_singleton] at hF'
    subst hF'
    exact ⟨hr, admFreq hsp hr⟩
  · intro X _ hX
    exact ⟨F, List.mem_singleton_self F, hX⟩
  · intro F' hF' X hX
    rw [List.mem_singleton] at hF'
    subst hF'
    exact hX
  · intro F' hF' A hA
    rw [List.mem_singleton] at hF'
    subst hF'
    exact ⟨A, hA, subset_refl A⟩

/-- Combining the outputs of two children.
Proof: `Fs₁ ++ Fs₂`; length by `List.length_append` and casts; (S1) from both;
(S2) by `hsplit` and the children's (S2) (the bound `X.card ≤ h` is the same);
(S3) by the children's (S3) and `hup`; (S4) by the children's (S4) and `hsub`. -/
theorem admOut_append {F G₁ G₂ : Finset (Finset σ)} {h j : ℕ} {b₁ b₂ b : ℝ}
    {Fs₁ Fs₂ : List (Finset (Finset σ))}
    (h₁ : admOut G₁ h j b₁ Fs₁) (h₂ : admOut G₂ h j b₂ Fs₂) (hb : b₁ + b₂ ≤ b)
    (hsplit : ∀ X : Finset σ, HitsAll X F → HitsAll X G₁ ∨ HitsAll X G₂)
    (hup₁ : ∀ X : Finset σ, HitsAll X G₁ → HitsAll X F)
    (hup₂ : ∀ X : Finset σ, HitsAll X G₂ → HitsAll X F)
    (hsub₁ : ∀ A ∈ G₁, ∃ A₀ ∈ F, A ⊆ A₀) (hsub₂ : ∀ A ∈ G₂, ∃ A₀ ∈ F, A ⊆ A₀) :
    admOut F h j b (Fs₁ ++ Fs₂) := by
  obtain ⟨l1, r1, k1, u1, s1⟩ := h₁
  obtain ⟨l2, r2, k2, u2, s2⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, Nat.cast_add]; linarith
  · intro F' hF'
    rcases List.mem_append.1 hF' with h | h
    · exact r1 F' h
    · exact r2 F' h
  · intro X hX hH
    rcases hsplit X hH with h | h
    · obtain ⟨F', hF', hh⟩ := k1 X hX h
      exact ⟨F', List.mem_append_left _ hF', hh⟩
    · obtain ⟨F', hF', hh⟩ := k2 X hX h
      exact ⟨F', List.mem_append_right _ hF', hh⟩
  · intro F' hF' X hX
    rcases List.mem_append.1 hF' with h | h
    · exact hup₁ X (u1 F' h X hX)
    · exact hup₂ X (u2 F' h X hX)
  · intro F' hF' A hA
    rcases List.mem_append.1 hF' with h | h
    · obtain ⟨B, hB, hAB⟩ := s1 F' h A hA
      obtain ⟨C, hC, hBC⟩ := hsub₁ B hB
      exact ⟨C, hC, hAB.trans hBC⟩
    · obtain ⟨B, hB, hAB⟩ := s2 F' h A hA
      obtain ⟨C, hC, hBC⟩ := hsub₂ B hB
      exact ⟨C, hC, hAB.trans hBC⟩

/-- From the reduction back to the family. Proof: hitting sets agree
(`admHits_reduce`); (S4) through `admReduce_subset`. -/
theorem admOut_of_reduce {F : Finset (Finset σ)} {h j : ℕ} {b : ℝ}
    {Fs : List (Finset (Finset σ))} (hout : admOut (admReduce F) h j b Fs) :
    admOut F h j b Fs := by
  obtain ⟨l, r, k, u, s⟩ := hout
  refine ⟨l, r, ?_, ?_, ?_⟩
  · intro X hX hH
    exact k X hX ((admHits_reduce X F).2 hH)
  · intro F' hF' X hX
    exact (admHits_reduce X F).1 (u F' hF' X hX)
  · intro F' hF' A hA
    obtain ⟨B, hB, hAB⟩ := s F' hF' A hA
    exact ⟨B, admReduce_subset F hB, hAB⟩

theorem admOut_mono {F : Finset (Finset σ)} {h j : ℕ} {b b' : ℝ}
    {Fs : List (Finset (Finset σ))} (hbb : b ≤ b') (hout : admOut F h j b Fs) :
    admOut F h j b' Fs :=
  ⟨hout.1.trans hbb, hout.2⟩

/-! ## Minimum feedback vertex sets -/

/-- `G[U]` has a minimum feedback vertex set. Proof: `U` itself is one
(`U \ U = ∅`, `MGraph.inPi_zero_empty` or vacuous); take `Nat.find` on the
size, as in `Proofs/AdmissibleExists.lean` (`ad_min_exists`). -/
theorem admFvsMin_exists (G : Graph) (U : Finset (Fin G.n)) :
    ∃ S, G.IsFVSOn U S ∧ ∀ S', G.IsFVSOn U S' → S.card ≤ S'.card := by
  have hk : ∃ c, ∃ S, G.IsFVSOn U S ∧ S.card = c :=
    ⟨U.card, U, ⟨subset_refl U, by intro v hv; simp at hv⟩, rfl⟩
  obtain ⟨S, hf, hc⟩ := Nat.find_spec hk
  refine ⟨S, hf, fun S' hf' => ?_⟩
  rw [hc]
  exact Nat.find_min' hk ⟨S', hf', rfl⟩

end SubexpDeletion
