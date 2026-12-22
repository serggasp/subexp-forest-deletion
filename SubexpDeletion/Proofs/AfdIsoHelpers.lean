module

public import SubexpDeletion.AFD

@[expose] public section

/-!
# Helpers for `thm:isolation` (Ta-Shma's isolation lemma): finset facts

Proof plan of `isolationLemma_holds` (Ta-Shma, ECCC TR15-080):
weights are `w x + 1 ∈ {1, …, R}` for `w : Fin u → Fin R`. Let `P` be the
set of `w` with `1 ≤ (w x).val` for all `x` (all weights `≥ 2`), so
`|P| = (R - 1)^u`. For `w ∈ P` pick a minimum-weight `S ∈ 𝒜` (`isoMinSet`)
and lower the weight by one on `S` (`isoDec S w`). Then `S` is the unique
minimum of `isoDec S w`, and the map `w ↦ isoDec (isoMinSet 𝒜 w) w` is
injective on `P` (the unique minimum of the image recovers `S`, and adding
one back on `S` recovers `w`). Hence `(R - 1)^u ≤ #isolating`, and dividing
by `R^u` gives `(1 - 1/R)^u ≤ #isolating / R^u`.

This file holds the general finset and arithmetic facts.
-/

open Finset

namespace SubexpDeletion

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Definitions -/

/-- Lower the value of `w` by one on `S` (truncated at `0`). -/
def isoDec {u R : ℕ} (S : Finset (Fin u)) (w : Fin u → Fin R) : Fin u → Fin R :=
  fun x => if x ∈ S then ⟨(w x).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (w x).isLt⟩
    else w x

open Classical in
/-- A minimum-weight member of `𝒜` under `w` (`∅` if `𝒜` is empty). -/
noncomputable def isoMinSet {u R : ℕ} (𝒜 : Finset (Finset (Fin u)))
    (w : Fin u → Fin R) : Finset (Fin u) :=
  if h : 𝒜.Nonempty then Classical.choose (𝒜.exists_min_image (isoWeight w) h) else ∅

/-! ## `isoDec` -/

/-- The value of `isoDec S w` at `x`.
Proof: `unfold isoDec; split_ifs <;> simp`. -/
theorem isoDec_val {u R : ℕ} (S : Finset (Fin u)) (w : Fin u → Fin R) (x : Fin u) :
    (isoDec S w x).val = if x ∈ S then (w x).val - 1 else (w x).val := by
  unfold isoDec; split_ifs <;> rfl

/-- `isoDec S` is injective on functions with all values `≥ 1`.
Proof: `funext x`; apply `congrFun h x`, rewrite both sides with `isoDec_val`,
`Fin.ext`; split on `x ∈ S` and close with `omega` using `h1 x`, `h2 x`. -/
theorem isoDec_injective {u R : ℕ} (S : Finset (Fin u)) (w₁ w₂ : Fin u → Fin R)
    (h1 : ∀ x, 1 ≤ (w₁ x).val) (h2 : ∀ x, 1 ≤ (w₂ x).val)
    (h : isoDec S w₁ = isoDec S w₂) : w₁ = w₂ := by
  funext x
  have hx := congrArg Fin.val (congrFun h x)
  rw [isoDec_val, isoDec_val] at hx
  apply Fin.ext
  have := h1 x; have := h2 x
  split_ifs at hx <;> omega

/-! ## Weights -/

/-- `|A ∩ S| = Σ_{x ∈ A} [x ∈ S]`.
Proof: `rw [← Finset.filter_mem_eq_inter]` (or `Finset.inter_comm` variants),
then `Finset.card_filter` / `Finset.sum_boole`. -/
theorem iso_card_inter_eq_sum {u : ℕ} (A S : Finset (Fin u)) :
    (A ∩ S).card = ∑ x ∈ A, (if x ∈ S then 1 else 0) := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]; simp

/-- Lowering by one on `S` lowers the weight of `A` by `|A ∩ S|`, provided
`w ≥ 1` on `S` (no truncation).
Proof: `unfold isoWeight`, rewrite `iso_card_inter_eq_sum`, combine into one
sum with `← Finset.sum_add_distrib`, then `Finset.sum_congr rfl`; for each
`x ∈ A` rewrite `isoDec_val` and split on `x ∈ S`, closing with `omega`
(using `hS x` in the `x ∈ S` case). -/
theorem isoWeight_isoDec_add {u R : ℕ} (S A : Finset (Fin u)) (w : Fin u → Fin R)
    (hS : ∀ x ∈ S, 1 ≤ (w x).val) :
    isoWeight (isoDec S w) A + (A ∩ S).card = isoWeight w A := by
  unfold isoWeight
  rw [iso_card_inter_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [isoDec_val]
  split_ifs with hx
  · have := hS x hx; omega
  · omega

/-- A proper superset has strictly larger weight (all weights are `≥ 1`).
Proof: `obtain ⟨x, hxB, hxA⟩ := Finset.exists_of_ssubset h`;
`isoWeight w B = isoWeight w A + Σ_{B \ A}` by `Finset.sum_sdiff (h.subset)`
(as `∑ x ∈ B \ A, f x + ∑ x ∈ A, f x = ∑ x ∈ B, f x`); the sum over `B \ A`
is positive because `x ∈ B \ A` and every term is `≥ 1`
(`Finset.sum_pos'` or `Finset.single_le_sum`). -/
theorem isoWeight_lt_of_ssubset {u R : ℕ} (w : Fin u → Fin R) {A B : Finset (Fin u)}
    (h : A ⊂ B) : isoWeight w A < isoWeight w B := by
  obtain ⟨x, hxB, hxA⟩ := Finset.exists_of_ssubset h
  unfold isoWeight
  rw [← Finset.sum_sdiff h.subset]
  have : 0 < ∑ x ∈ B \ A, ((w x).val + 1) :=
    Finset.sum_pos (fun _ _ => Nat.succ_pos _) ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩
  omega

/-- If `S ⊄ T` then `|T ∩ S| < |S|`.
Proof: `Finset.card_lt_card`; `T ∩ S ⊂ S` because `T ∩ S ⊆ S`
(`Finset.inter_subset_right`) and `T ∩ S ≠ S` (otherwise
`S = T ∩ S ⊆ T`, using `Finset.inter_subset_left`). -/
theorem iso_card_inter_lt {u : ℕ} {S T : Finset (Fin u)} (h : ¬ S ⊆ T) :
    (T ∩ S).card < S.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun he => h ?_⟩
  rw [← he]; exact Finset.inter_subset_left

/-- If `S ⊆ T` then `|T ∩ S| = |S|`.
Proof: `rw [Finset.inter_eq_right.mpr h]`. -/
theorem iso_card_inter_eq {u : ℕ} {S T : Finset (Fin u)} (h : S ⊆ T) :
    (T ∩ S).card = S.card := by
  rw [Finset.inter_eq_right.mpr h]

/-- Two sets that are both strict unique minima of the same weight in `𝒜`
are equal.
Proof: `by_contra hne`; `h₁ S₂ hS₂ (Ne.symm hne)` and `h₂ S₁ hS₁ hne` give
`a < b` and `b < a`; close with `lt_asymm` / `omega`. -/
theorem iso_unique_min_eq {u R : ℕ} (𝒜 : Finset (Finset (Fin u))) (v : Fin u → Fin R)
    {S₁ S₂ : Finset (Fin u)} (hS₁ : S₁ ∈ 𝒜) (hS₂ : S₂ ∈ 𝒜)
    (h₁ : ∀ A' ∈ 𝒜, A' ≠ S₁ → isoWeight v S₁ < isoWeight v A')
    (h₂ : ∀ A' ∈ 𝒜, A' ≠ S₂ → isoWeight v S₂ < isoWeight v A') : S₁ = S₂ := by
  by_contra hne
  have a := h₁ S₂ hS₂ (Ne.symm hne)
  have b := h₂ S₁ hS₁ hne
  omega

/-! ## `isoMinSet` -/

/-- `isoMinSet 𝒜 w ∈ 𝒜` for non-empty `𝒜`.
Proof: `unfold isoMinSet; rw [dif_pos h]`, then
`(Classical.choose_spec (𝒜.exists_min_image (isoWeight w) h)).1`. -/
theorem isoMinSet_mem {u R : ℕ} (𝒜 : Finset (Finset (Fin u))) (w : Fin u → Fin R)
    (h : 𝒜.Nonempty) : isoMinSet 𝒜 w ∈ 𝒜 := by
  simp only [isoMinSet, h, ↓reduceDIte]
  exact (Classical.choose_spec (𝒜.exists_min_image (isoWeight w) h)).1

/-- `isoMinSet 𝒜 w` has minimum weight in `𝒜`.
Proof: `unfold isoMinSet; rw [dif_pos h]`, then
`(Classical.choose_spec (𝒜.exists_min_image (isoWeight w) h)).2 T hT`. -/
theorem isoMinSet_le {u R : ℕ} (𝒜 : Finset (Finset (Fin u))) (w : Fin u → Fin R)
    (h : 𝒜.Nonempty) : ∀ T ∈ 𝒜, isoWeight w (isoMinSet 𝒜 w) ≤ isoWeight w T := by
  intro T hT
  simp only [isoMinSet, h, ↓reduceDIte]
  exact (Classical.choose_spec (𝒜.exists_min_image (isoWeight w) h)).2 T hT

/-! ## Counting -/

/-- `|{i : Fin R | 1 ≤ i}| = R - 1`.
Proof: the filter is the complement of `{i | i.val = 0}`; or for `R = 0`
everything is empty, and for `R = R' + 1` use `Fin.univ_succ` /
the bijection `Fin.succ : Fin R' → {i | 1 ≤ i}` (`Finset.card_map`,
`Fin.card_filter_univ_succ`), or `Finset.card_filter` + `Fin.sum_univ_succ`
and `simp`. -/
theorem iso_card_fin_pos (R : ℕ) :
    (univ.filter (fun i : Fin R => 1 ≤ i.val)).card = R - 1 := by
  cases R with
  | zero => simp
  | succ R =>
    rw [Finset.card_filter, Fin.sum_univ_succ]; simp

/-- The functions `Fin u → Fin R` with all values `≥ 1` number `(R - 1)^u`.
Proof: the filter equals `Fintype.piFinset (fun _ => univ.filter (1 ≤ ·.val))`
(`ext w; simp [Fintype.mem_piFinset]`); then `Fintype.card_piFinset`,
`Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin` and
`iso_card_fin_pos`. -/
theorem iso_card_pos_funs (u R : ℕ) :
    (univ.filter (fun w : Fin u → Fin R => ∀ x, 1 ≤ (w x).val)).card = (R - 1) ^ u := by
  have : (univ.filter (fun w : Fin u → Fin R => ∀ x, 1 ≤ (w x).val)) =
      Fintype.piFinset (fun _ => univ.filter (fun i : Fin R => 1 ≤ i.val)) := by
    ext w; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    iso_card_fin_pos]

/-- The real-number conclusion from the counting bound.
Proof: with `hR0 : (0 : ℝ) < R`, rewrite `1 - 1/R = ((R - 1 : ℕ) : ℝ) / R`
(`Nat.cast_sub (by omega : 1 ≤ R)`, `field_simp`), then `div_pow`; apply
`div_le_div_of_nonneg_right` (or `div_le_div_iff_of_pos_right`) with
`pow_pos hR0 u`, and finish with `exact_mod_cast` from `h`
(`Nat.cast_pow`). -/
theorem iso_real_bound (u R N : ℕ) (hR : 2 ≤ R) (h : (R - 1) ^ u ≤ N) :
    ((1 : ℝ) - 1 / R) ^ u ≤ (N : ℝ) / (R : ℝ) ^ u := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have e : (1 : ℝ) - 1 / R = ((R - 1 : ℕ) : ℝ) / R := by
    rw [Nat.cast_sub (by omega : 1 ≤ R)]; field_simp; simp
  rw [e, div_pow]
  apply div_le_div_of_nonneg_right _ (pow_pos hR0 u).le
  exact_mod_cast h

end SubexpDeletion
