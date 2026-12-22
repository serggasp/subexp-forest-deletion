module

public import SubexpDeletion.Proofs.AfdIsoHelpers

@[expose] public section

/-!
# `thm:isolation` (Ta-Shma's isolation lemma): main argument

See the module docstring of `SubexpDeletion.Proofs.AfdIsoHelpers` for the
proof plan. The map is `isoLower 𝒜 w = isoDec (isoMinSet 𝒜 w) w`, from the
functions with all values `≥ 1` (weights `≥ 2`) to the isolating ones.
-/

open Finset

namespace SubexpDeletion

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- Ta-Shma's map: lower by one on a minimum-weight member of `𝒜`. -/
noncomputable def isoLower {u R : ℕ} (𝒜 : Finset (Finset (Fin u)))
    (w : Fin u → Fin R) : Fin u → Fin R :=
  isoDec (isoMinSet 𝒜 w) w

/-- If `S ∈ 𝒜` has minimum weight under `w` and `w ≥ 1` everywhere, then
`S` is the unique minimum of `isoDec S w`.
Proof: let `T ∈ 𝒜`, `T ≠ S`. From `isoWeight_isoDec_add` (with `hS` from
`hpos`) for `A = S` and `A = T`:
`w'(S) + |S ∩ S| = w(S)` and `w'(T) + |T ∩ S| = w(T)`; `S ∩ S = S`
(`Finset.inter_self`). Case `S ⊆ T`: then `S ⊂ T`
(`Finset.ssubset_iff_subset_ne`, `hne.symm`), so `w(S) < w(T)` by
`isoWeight_lt_of_ssubset`, and `|T ∩ S| = |S|` by `iso_card_inter_eq`;
`omega`. Case `¬ S ⊆ T`: `|T ∩ S| < |S|` by `iso_card_inter_lt` and
`w(S) ≤ w(T)` by `hmin`; `omega`. -/
theorem isoDec_isolates {u R : ℕ} (𝒜 : Finset (Finset (Fin u))) (w : Fin u → Fin R)
    (S : Finset (Fin u)) (hpos : ∀ x, 1 ≤ (w x).val)
    (hmin : ∀ T ∈ 𝒜, isoWeight w S ≤ isoWeight w T) :
    ∀ T ∈ 𝒜, T ≠ S → isoWeight (isoDec S w) S < isoWeight (isoDec S w) T := by
  intro T hT hne
  have h1 := isoWeight_isoDec_add S S w (fun x _ => hpos x)
  have h2 := isoWeight_isoDec_add S T w (fun x _ => hpos x)
  rw [Finset.inter_self] at h1
  by_cases hST : S ⊆ T
  · have := isoWeight_lt_of_ssubset w (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne.symm⟩)
    have := iso_card_inter_eq hST
    omega
  · have := iso_card_inter_lt hST
    have := hmin T hT
    omega

/-- `isoLower 𝒜 w` has the isolated minimum `isoMinSet 𝒜 w`.
Proof: `unfold isoLower`; apply `isoDec_isolates` with
`isoMinSet_le 𝒜 w h`. -/
theorem isoLower_isolates {u R : ℕ} (𝒜 : Finset (Finset (Fin u))) (w : Fin u → Fin R)
    (h : 𝒜.Nonempty) (hpos : ∀ x, 1 ≤ (w x).val) :
    ∀ T ∈ 𝒜, T ≠ isoMinSet 𝒜 w →
      isoWeight (isoLower 𝒜 w) (isoMinSet 𝒜 w) < isoWeight (isoLower 𝒜 w) T := by
  unfold isoLower
  exact isoDec_isolates 𝒜 w _ hpos (isoMinSet_le 𝒜 w h)

/-- `isoLower 𝒜` is injective on the functions with all values `≥ 1`.
Proof: `S₁ := isoMinSet 𝒜 w₁`, `S₂ := isoMinSet 𝒜 w₂`. With
`v := isoLower 𝒜 w₁ = isoLower 𝒜 w₂` (from `heq`), both `S₁` and `S₂` are
unique minima of `v` in `𝒜` (`isoLower_isolates`, `isoMinSet_mem`; rewrite
`heq` in the second), so `S₁ = S₂` by `iso_unique_min_eq`. Then `heq`
reads `isoDec S₁ w₁ = isoDec S₁ w₂` (unfold `isoLower`, rewrite `S₂ = S₁`),
and `isoDec_injective` finishes. -/
theorem isoLower_injOn {u R : ℕ} (𝒜 : Finset (Finset (Fin u))) (h : 𝒜.Nonempty)
    (w₁ w₂ : Fin u → Fin R) (h1 : ∀ x, 1 ≤ (w₁ x).val) (h2 : ∀ x, 1 ≤ (w₂ x).val)
    (heq : isoLower 𝒜 w₁ = isoLower 𝒜 w₂) : w₁ = w₂ := by
  have hS : isoMinSet 𝒜 w₁ = isoMinSet 𝒜 w₂ := by
    have a := isoLower_isolates 𝒜 w₁ h h1
    have b := isoLower_isolates 𝒜 w₂ h h2
    rw [← heq] at b
    exact iso_unique_min_eq 𝒜 _ (isoMinSet_mem 𝒜 w₁ h) (isoMinSet_mem 𝒜 w₂ h) a b
  unfold isoLower at heq
  rw [hS] at heq
  exact isoDec_injective _ w₁ w₂ h1 h2 heq

open Classical in
/-- The counting form of the isolation lemma: `(R - 1)^u ≤ #isolating`.
Proof: `rw [← iso_card_pos_funs u R]`; apply `Finset.card_le_card_of_injOn
(isoLower 𝒜)`. Maps-to: for `w` in the source filter (`Finset.mem_filter`,
`Finset.coe_filter`), `isoLower 𝒜 w` is in the target filter with witness
`isoMinSet 𝒜 w` (`isoMinSet_mem`, `isoLower_isolates`). Injectivity on the
source: `isoLower_injOn`. (If the decidability instances of the two filters
differ from those elaborated here, use `convert` or `Finset.filter_congr_decidable`.) -/
theorem iso_count (u R : ℕ) (𝒜 : Finset (Finset (Fin u))) (h : 𝒜.Nonempty) :
    (R - 1) ^ u ≤
      (univ.filter (fun w : Fin u → Fin R =>
          ∃ A ∈ 𝒜, ∀ A' ∈ 𝒜, A' ≠ A → isoWeight w A < isoWeight w A')).card := by
  rw [← iso_card_pos_funs u R]
  apply Finset.card_le_card_of_injOn (isoLower 𝒜)
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨isoMinSet 𝒜 w, isoMinSet_mem 𝒜 w h, isoLower_isolates 𝒜 w h hw⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hw₁ hw₂
    exact isoLower_injOn 𝒜 h w₁ w₂ hw₁ hw₂ heq

namespace Proved

/-- The isolation lemma holds (so the hypothesis of `afd_correct_and_time`
is satisfiable). -/
theorem isolationLemma_holds : IsolationLemma := by
  intro u R 𝒜 hR h𝒜
  exact iso_real_bound u R _ hR (iso_count u R 𝒜 h𝒜)

end Proved

end SubexpDeletion
