module

public import SubexpDeletion.Proofs.AdmHelpers

@[expose] public section

/-!
# Admissible models exist (prefix `adm`)

The measure argument of Kundu et al., Appendix B (rank 3), giving the existence
half of `thm:sparsify`, and the cost-0 model answering every query by
classical choice. Definitions are in `AdmHelpers.lean`.

Outline:
* `τ` and the measured weight (`admTau_*`, `admWUpTo_*`);
* Lemma B.4 (`admMu_nonneg`): a family with a hitting set of size `≤ h` has
  `μ ≥ 0`;
* Lemma B.5 (`admB5`): adding `k`-sets `Q` decreases `μ` by `w_k |Q| / 2`;
* the choice of the flower (`admChoose`) and Lemma B.6 for both children;
* the branching step (`admBranch`) and the recursion (`admRec`), by strong
  induction on the incidence length;
* the model and the targets.
-/

open Finset Algolean.Algorithms Cslib
open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

variable {σ : Type}

/-! ## `τ` and the measured weight -/

theorem admTau_ge_one (j : ℕ) (F : Finset (Finset σ)) : 1 ≤ admTau j F := by
  unfold admTau; split_ifs <;> omega

theorem admTau_le_three (j : ℕ) (F : Finset (Finset σ)) : admTau j F ≤ 3 := by
  unfold admTau; split_ifs <;> omega

/-- The layers `2, …, τ` are almost sparse. Proof: unfold, `split_ifs`,
`interval_cases s`. -/
theorem admTau_spec (j : ℕ) (F : Finset (Finset σ)) {s : ℕ} (hs2 : 2 ≤ s)
    (hs : s ≤ admTau j F) : admLS j 2 (admLayer F s) s := by
  unfold admTau at hs
  split_ifs at hs with h2 h3
  · interval_cases s
    · exact h2
    · exact h3
  · interval_cases s; exact h2
  · omega

/-- `τ` is at least every `m ≤ 3` whose layers `2, …, m` are almost sparse.
Proof: unfold, `split_ifs`, and apply the hypothesis at `s = 2` / `s = 3`. -/
theorem admTau_ge (j : ℕ) (F : Finset (Finset σ)) {m : ℕ} (hm : m ≤ 3)
    (h : ∀ s, 2 ≤ s → s ≤ m → admLS j 2 (admLayer F s) s) : m ≤ admTau j F := by
  unfold admTau
  by_cases hm1 : m ≤ 1
  · split_ifs <;> omega
  · simp only [h 2 le_rfl (by omega), ↓reduceIte]
    by_cases hm2 : m ≤ 2
    · split_ifs <;> omega
    · simp only [h 3 (by omega) (by omega), ↓reduceIte]
      exact hm

/-- If `G`'s layers `2, …, τ(F)` are almost sparse then `τ(F) ≤ τ(G)`. -/
theorem admTau_mono (j : ℕ) {F G : Finset (Finset σ)}
    (h : ∀ s, 2 ≤ s → s ≤ admTau j F → admLS j 2 (admLayer G s) s) :
    admTau j F ≤ admTau j G :=
  admTau_ge j G (admTau_le_three j F) h

theorem admWUpTo_nonneg (j : ℕ) (F : Finset (Finset σ)) (m : ℕ) : 0 ≤ admWUpTo j F m := by
  unfold admWUpTo
  apply Finset.sum_nonneg
  intro s _
  have := admW_pos j s
  positivity

/-- Proof: `Finset.sum_le_sum_of_subset_of_nonneg` with `Icc_subset_Icc`. -/
theorem admWUpTo_mono (j : ℕ) (F : Finset (Finset σ)) {m m' : ℕ} (hm : m ≤ m') :
    admWUpTo j F m ≤ admWUpTo j F m' := by
  unfold admWUpTo
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hm)
  intro s _ _
  have := admW_pos j s
  positivity

theorem admMu_le (j h : ℕ) (F : Finset (Finset σ)) : admMu j h F ≤ h := by
  unfold admMu
  have := admWUpTo_nonneg j F (admTau j F)
  linarith

/-! ## Lemma B.4 -/

-- proof of `admLayer_one_card` by claude-haiku (fallback, compile round 2)
/-- Each singleton of `F` is `{x}` with `x ∈ X`, so `|F_1| ≤ |X|`.
Proof: the map `A ↦ the element of A` is injective on `F_1` into `X`
(`Finset.card_le_card_of_injOn`, `Finset.card_eq_one`). -/
theorem admLayer_one_card {X : Finset σ} {F : Finset (Finset σ)} (hX : HitsAll X F) :
    (admLayer F 1).card ≤ X.card := by
  let e : σ ↪ Finset σ := ⟨fun x => ({x} : Finset σ), Finset.singleton_injective⟩
  have hsub : admLayer F 1 ⊆ X.map e := by
    intro A hA
    rw [admMem_layer] at hA
    obtain ⟨hAF, hc⟩ := hA
    obtain ⟨y, hyA, hyX⟩ := hX A hAF
    rw [Finset.mem_map]
    refine ⟨y, hyX, ?_⟩
    rw [Finset.card_eq_one] at hc
    obtain ⟨a, rfl⟩ := hc
    rw [Finset.mem_singleton] at hyA
    subst hyA
    rfl
  exact (Finset.card_le_card hsub).trans (Finset.card_map e).le

-- proof of `admLayer_card_le` by claude-haiku (fallback, compile round 1)
/-- In an almost sparse layer `s ≥ 2`, `|F_s| ≤ |X| · 2 t_{s-1}`.
Proof: `F_s ⊆ X.biUnion (fun x => F_s.filter ({x} ⊆ ·))` (each set meets `X`);
`Finset.card_biUnion_le`; each part `< 2 t_{s-1}` by `admStar` with `S = {x}`. -/
theorem admLayer_card_le {j : ℕ} {X : Finset σ} {F : Finset (Finset σ)} {s : ℕ}
    (hs : 2 ≤ s) (has : admLS j 2 (admLayer F s) s) (hX : HitsAll X F) :
    ((admLayer F s).card : ℝ) ≤ X.card * (2 * admT j (s - 1)) := by
  have hL : ∀ A ∈ admLayer F s, A.card = s := fun A hA => (admMem_layer.1 hA).2
  have hsub : admLayer F s ⊆ X.biUnion
      (fun x => (admLayer F s).filter (fun A => ({x} : Finset σ) ⊆ A)) := by
    intro A hA
    obtain ⟨y, hyA, hyX⟩ := hX A (admLayer_subset F s hA)
    rw [Finset.mem_biUnion]
    refine ⟨y, hyX, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hA, Finset.singleton_subset_iff.2 hyA⟩
  have hcard : (admLayer F s).card ≤
      ∑ x ∈ X, ((admLayer F s).filter (fun A => ({x} : Finset σ) ⊆ A)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : ((admLayer F s).card : ℝ) ≤
      ∑ x ∈ X, (((admLayer F s).filter (fun A => ({x} : Finset σ) ⊆ A)).card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at this
    exact this
  have hbound : ∀ x ∈ X,
      (((admLayer F s).filter (fun A => ({x} : Finset σ) ⊆ A)).card : ℝ) ≤ 2 * admT j (s - 1) := by
    intro x _
    have := admStar (c := 2) (by norm_num) has hL (S := {x}) (Finset.singleton_nonempty x)
      (by rw [Finset.card_singleton]; omega)
    rw [Finset.card_singleton] at this
    exact this.le
  calc ((admLayer F s).card : ℝ)
      ≤ ∑ x ∈ X, (((admLayer F s).filter (fun A => ({x} : Finset σ) ⊆ A)).card : ℝ) := hreal
    _ ≤ ∑ x ∈ X, 2 * admT j (s - 1) := Finset.sum_le_sum hbound
    _ = X.card * (2 * admT j (s - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]

-- proof of `admB4_term` by claude-haiku (fallback, compile round 1)
/-- Per-term bound for B.4: `w_1 |F_1| ≤ |X|/2`, and `w_s |F_s| ≤ |X|/12` for
`2 ≤ s ≤ τ`. Proof: `admW j 1 = 1/2`; `admLayer_card_le`, `admTau_spec`,
`admW_mul_T` (`k = 1`). -/
theorem admB4_term {j : ℕ} {X : Finset σ} {F : Finset (Finset σ)} (hX : HitsAll X F)
    {s : ℕ} (hs : s ∈ Icc 1 (admTau j F)) :
    admW j s * ((admLayer F s).card : ℝ) ≤ (if s = 1 then (X.card : ℝ) / 2 else X.card / 12) := by
  have hW1 : admW j 1 = 1 / 2 := by
    unfold admW; norm_num
  obtain ⟨h1, hτ⟩ := Finset.mem_Icc.1 hs
  by_cases hs1 : s = 1
  · subst hs1
    simp only [↓reduceIte]
    have hc : ((admLayer F 1).card : ℝ) ≤ X.card := by
      exact_mod_cast admLayer_one_card hX
    rw [hW1]
    linarith
  · have hs2 : 2 ≤ s := by omega
    have hsp := admTau_spec j F hs2 hτ
    have hc := admLayer_card_le hs2 hsp hX
    have hWpos := admW_pos j s
    have hmt := admW_mul_T j (k := 1) (s := s) le_rfl h1
    simp only [hs1, ↓reduceIte]
    calc admW j s * ((admLayer F s).card : ℝ)
        ≤ admW j s * (X.card * (2 * admT j (s - 1))) :=
          mul_le_mul_of_nonneg_left hc hWpos.le
      _ = 2 * X.card * (admW j s * admT j (s - 1)) := by ring
      _ = 2 * X.card * (admW j 1 / 12) := by rw [hmt]
      _ = X.card / 12 := by rw [hW1]; ring

-- proof of `admMu_nonneg` by claude-haiku (fallback, compile round 1)
/-- Lemma B.4: a family with a hitting set of size at most `h` has `μ ≥ 0`.
Proof: `admWUpTo j F τ ≤ |X|/2 + 2·|X|/12 ≤ |X| ≤ h` by summing `admB4_term`
over `Icc 1 τ` (`τ ∈ {1,2,3}`, `interval_cases`). -/
theorem admMu_nonneg {j h : ℕ} {X : Finset σ} {F : Finset (Finset σ)} (hXh : X.card ≤ h)
    (hX : HitsAll X F) : 0 ≤ admMu j h F := by
  have hτ3 := admTau_le_three j F
  have hsum : admWUpTo j F (admTau j F) ≤
      ∑ s ∈ Icc 1 3, (if s = 1 then (X.card : ℝ) / 2 else X.card / 12) := by
    unfold admWUpTo
    calc ∑ s ∈ Icc 1 (admTau j F), admW j s * ((admLayer F s).card : ℝ)
        ≤ ∑ s ∈ Icc 1 (admTau j F), (if s = 1 then (X.card : ℝ) / 2 else X.card / 12) :=
          Finset.sum_le_sum (fun s hs => admB4_term hX hs)
      _ ≤ ∑ s ∈ Icc 1 3, (if s = 1 then (X.card : ℝ) / 2 else X.card / 12) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hτ3)
            (fun s _ _ => by split_ifs <;> positivity)
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hcompute : ∑ s ∈ Icc 1 3, (if s = 1 then (X.card : ℝ) / 2 else X.card / 12)
      = (X.card : ℝ) / 2 + X.card / 12 + X.card / 12 := by
    rw [hIcc]
    norm_num [Finset.sum_insert]
    ring
  have hXh' : (X.card : ℝ) ≤ h := by exact_mod_cast hXh
  have hX0 : (0 : ℝ) ≤ X.card := by positivity
  unfold admMu
  linarith [hsum, hcompute]

/-! ## Lemma B.5 -/

-- proof of `admB5_gt` by claude-haiku (fallback, compile round 2)
/-- Layer `s > k` of `G = reduce(F ∪ Q)` loses at most `|Q| · 2 t_{s-k}` sets
when layer `s` of `F` is almost sparse.
Proof: `F_s \ G_s ⊆ Q.biUnion (fun S => F_s.filter (S ⊆ ·))` (`admRemoved`);
`Finset.card_biUnion_le`; each part `< 2 t_{s-k}` (`admStar`, `S` nonempty as
`|S| = k ≥ 1`); `|F_s| ≤ |G_s| + |F_s \ G_s|`. -/
theorem admB5_gt {j : ℕ} {F Q : Finset (Finset σ)} (hF : admReduced F) {k s : ℕ}
    (hk1 : 1 ≤ k) (hQ : ∀ S ∈ Q, S.card = k) (hks : k < s)
    (has : admLS j 2 (admLayer F s) s) :
    ((admLayer F s).card : ℝ) ≤
      (admLayer (admReduce (F ∪ Q)) s).card + Q.card * (2 * admT j (s - k)) := by
  have hL : ∀ A ∈ admLayer F s, A.card = s := fun A hA => (admMem_layer.1 hA).2
  have hsub : admLayer F s ⊆ admLayer (admReduce (F ∪ Q)) s ∪
      Q.biUnion (fun S => (admLayer F s).filter (fun A => S ⊆ A)) := by
    intro A hA
    by_cases hr : A ∈ admReduce (F ∪ Q)
    · exact Finset.mem_union_left _ (admMem_layer.2 ⟨hr, (admMem_layer.1 hA).2⟩)
    · obtain ⟨S, hS, hSA, _⟩ := admRemoved hF (admMem_layer.1 hA).1 hr
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨S, hS, ?_⟩)
      exact Finset.mem_filter.2 ⟨hA, hSA⟩
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := Finset.card_union_le (admLayer (admReduce (F ∪ Q)) s)
    (Q.biUnion (fun S => (admLayer F s).filter (fun A => S ⊆ A)))
  have hcard3 := Finset.card_biUnion_le (s := Q)
    (t := fun S => (admLayer F s).filter (fun A => S ⊆ A))
  have hcard := (hcard1.trans hcard2).trans (Nat.add_le_add_left hcard3 _)
  have hreal : ((admLayer F s).card : ℝ) ≤ ((admLayer (admReduce (F ∪ Q)) s).card : ℝ) +
      ((∑ S ∈ Q, ((admLayer F s).filter (fun A => S ⊆ A)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hbound : ∀ S ∈ Q,
      (((admLayer F s).filter (fun A => S ⊆ A)).card : ℝ) ≤ 2 * admT j (s - k) := by
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.1 (by rw [hQ S hS]; omega)
    have := admStar (c := 2) (by norm_num) has hL hSne (by rw [hQ S hS]; exact hks)
    rw [hQ S hS] at this
    exact this.le
  have hsumR : ((∑ S ∈ Q, ((admLayer F s).filter (fun A => S ⊆ A)).card : ℕ) : ℝ) ≤
      Q.card * (2 * admT j (s - k)) := by
    push_cast
    calc ∑ S ∈ Q, (((admLayer F s).filter (fun A => S ⊆ A)).card : ℝ)
        ≤ ∑ S ∈ Q, 2 * admT j (s - k) := Finset.sum_le_sum hbound
      _ = Q.card * (2 * admT j (s - k)) := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith [hreal, hsumR]

-- proof of `admB5_layer` by claude-haiku (fallback, compile round 1)
/-- The per-layer bound used in `admSum_gain`, for `1 ≤ s ≤ τ(F)`:
`w_s|F_s| + [s = k] w_k|Q| - [k < s] w_k|Q|/6 ≤ w_s|G_s|`.
Proof: three cases: `s < k` (`admLayer_reduce_lt`), `s = k`
(`admLayer_reduce_eq`, `Finset.card_union_of_disjoint`, `admDisjoint_new`
restricted to the layer), `s > k` (`admB5_gt`, `admTau_spec`, `admW_mul_T`). -/
theorem admB5_layer {j : ℕ} {F Q : Finset (Finset σ)} (hF : admReduced F) {k : ℕ}
    (hk1 : 1 ≤ k) (hQ : ∀ S ∈ Q, S.card = k) (hnew : ∀ B ∈ F, ∀ S ∈ Q, ¬ B ⊆ S)
    {s : ℕ} (hs : s ∈ Icc 1 (admTau j F)) :
    admW j s * (admLayer F s).card + (if s = k then admW j k * Q.card else 0)
      - (if k < s then admW j k * Q.card / 6 else 0) ≤
      admW j s * (admLayer (admReduce (F ∪ Q)) s).card := by
  rcases lt_trichotomy s k with hlt | heq | hgt
  · have hne : s ≠ k := by omega
    have hnlt : ¬ k < s := by omega
    rw [admLayer_reduce_lt hF hQ hlt]
    simp [hne, hnlt]
  · have hL : admLayer (admReduce (F ∪ Q)) s = admLayer F s ∪ Q := by
      rw [heq]; exact admLayer_reduce_eq hF hQ hnew
    have hdisj : Disjoint (admLayer F s) Q := by
      rw [Finset.disjoint_left]
      intro A hA hAQ
      exact hnew A (admMem_layer.1 hA).1 A hAQ (subset_refl A)
    rw [hL, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    simp only [heq, lt_self_iff_false, eq_self_iff_true, if_true, ↓reduceIte, sub_zero]
    linarith
  · have hs2 : 2 ≤ s := by omega
    have hsp := admTau_spec j F hs2 (Finset.mem_Icc.1 hs).2
    have hg := admB5_gt hF hk1 hQ hgt hsp
    have hmt := admW_mul_T j hk1 hgt.le
    have hw := admW_pos j s
    have hh := mul_le_mul_of_nonneg_left hg hw.le
    have e : admW j s * ((Q.card : ℝ) * (2 * admT j (s - k))) = (Q.card : ℝ) * admW j k / 6 := by
      have h12 : admW j k = 12 * (admW j s * admT j (s - k)) := by linarith [hmt]
      rw [h12]; ring
    have hne : s ≠ k := by omega
    simp only [hne, hgt, ↓reduceIte]
    linarith [hh, e]

-- proof of `admB5_tau` by claude-haiku (fallback, compile round 1)
/-- `τ` does not decrease when `k`-sets are added (`k ≤ τ`, layer `k` stays
almost sparse). Proof: `admTau_mono`; for `2 ≤ s ≤ τ(F)`: `s < k` equal layer
(`admLayer_reduce_lt`, `admTau_spec`); `s = k` (`admLayer_reduce_eq`, `has`);
`s > k` subset (`admLayer_reduce_gt`, `admLS_subset`, `admTau_spec`). -/
theorem admB5_tau {j : ℕ} {F Q : Finset (Finset σ)} (hF : admReduced F) {k : ℕ}
    (hQ : ∀ S ∈ Q, S.card = k) (hnew : ∀ B ∈ F, ∀ S ∈ Q, ¬ B ⊆ S)
    (has : admLS j 2 (admLayer F k ∪ Q) k) :
    admTau j F ≤ admTau j (admReduce (F ∪ Q)) := by
  apply admTau_mono
  intro s hs2 hs
  rcases lt_trichotomy s k with hlt | heq | hgt
  · rw [admLayer_reduce_lt hF hQ hlt]
    exact admTau_spec j F hs2 hs
  · have hL : admLayer (admReduce (F ∪ Q)) s = admLayer F s ∪ Q := by
      rw [heq]; exact admLayer_reduce_eq hF hQ hnew
    rw [hL, heq]
    exact has
  · exact admLS_subset (admLayer_reduce_gt hQ hgt) (admTau_spec j F hs2 hs)

-- proof of `admB5` by claude-haiku (fallback, compile round 1)
/-- Lemma B.5 (rank 3). Proof: `μ(G) = h - W(G, τG) ≤ h - W(G, τF)`
(`admB5_tau`, `admWUpTo_mono`); `admSum_gain` with `a s = w_s|G_s|`,
`b s = w_s|F_s|`, `e = w_k|Q|`, `c = w_k|Q|/6` (`admB5_layer`,
`admTau_le_three`) gives `W(G, τF) ≥ W(F, τF) + w_k|Q| - w_k|Q|/3`; and
`2/3 ≥ 1/2` with `admW_pos`. -/
theorem admB5 {j h : ℕ} {F Q : Finset (Finset σ)} (hF : admReduced F) {k : ℕ}
    (hk1 : 1 ≤ k) (hkτ : k ≤ admTau j F) (hQ : ∀ S ∈ Q, S.card = k)
    (hnew : ∀ B ∈ F, ∀ S ∈ Q, ¬ B ⊆ S) (has : admLS j 2 (admLayer F k ∪ Q) k) :
    admMu j h (admReduce (F ∪ Q)) ≤ admMu j h F - admW j k / 2 * Q.card := by
  have hτ3 := admTau_le_three j F
  have hkI : k ∈ Icc 1 (admTau j F) := Finset.mem_Icc.2 ⟨hk1, hkτ⟩
  have hk_w : 0 ≤ admW j k * (Q.card : ℝ) := mul_nonneg (admW_pos j k).le (Nat.cast_nonneg _)
  have hmono : admTau j F ≤ admTau j (admReduce (F ∪ Q)) := admB5_tau hF hQ hnew has
  have hWmono := admWUpTo_mono j (admReduce (F ∪ Q)) hmono
  have hper : ∑ s ∈ Icc 1 (admTau j F), (admW j s * ((admLayer F s).card : ℝ)
      + (if s = k then admW j k * Q.card else 0)
      - (if k < s then admW j k * Q.card / 6 else 0)) ≤
      ∑ s ∈ Icc 1 (admTau j F), admW j s * ((admLayer (admReduce (F ∪ Q)) s).card : ℝ) :=
    Finset.sum_le_sum (fun s hs => admB5_layer hF hk1 hQ hnew hs)
  have hsplit : ∑ s ∈ Icc 1 (admTau j F), (admW j s * ((admLayer F s).card : ℝ)
      + (if s = k then admW j k * Q.card else 0)
      - (if k < s then admW j k * Q.card / 6 else 0)) =
      (∑ s ∈ Icc 1 (admTau j F), admW j s * ((admLayer F s).card : ℝ))
        + admW j k * Q.card
        - ∑ s ∈ Icc 1 (admTau j F), (if k < s then admW j k * Q.card / 6 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hkI]
  have hbd : ∑ s ∈ Icc 1 (admTau j F), (if k < s then admW j k * Q.card / 6 else 0)
      ≤ admW j k * Q.card / 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Icc 1 (admTau j F)).filter (fun s => k < s) ⊆ Icc 2 3 := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      rw [Finset.mem_Icc]
      omega
    have hcard : (((Icc 1 (admTau j F)).filter (fun s => k < s)).card : ℝ) ≤ 2 := by
      have h1 := Finset.card_le_card hsub
      have h2 : (Icc 2 3 : Finset ℕ).card = 2 := by simp
      rw [h2] at h1
      exact_mod_cast h1
    have hc : 0 ≤ admW j k * Q.card / 6 := div_nonneg hk_w (by norm_num)
    have := mul_le_mul_of_nonneg_right hcard hc
    linarith
  unfold admMu
  unfold admWUpTo at hWmono ⊢
  linarith [hWmono, hper, hsplit, hbd, hk_w]

/-! ## Choosing the flower -/

/-- A non-sparse family has an eligible flower. Proof: unfold `admSparse`,
`admLS`, `push Not`. -/
theorem admNotSparse_exists {j : ℕ} {F : Finset (Finset σ)} (hns : ¬ admSparse j F) :
    ∃ s, ∃ Z ⊆ admLayer F s, Z.Nonempty ∧ (admCore Z).Nonempty ∧ (admCore Z).card < s ∧
      admT j (s - (admCore Z).card) ≤ Z.card := by
  unfold admSparse admLS at hns
  push Not at hns
  obtain ⟨s, Z, hZ, hne, hc, hlt, hle⟩ := hns
  exact ⟨s, Z, hZ, hne, hc, hlt, by simpa using hle⟩

-- proof of `admChoose` by claude-haiku (fallback, compile round 1)
/-- The flower of the recursive step: in the least non-sparse layer `s`, an
eligible flower of least petal size.
Proof: `s := Nat.find` of `¬ admLS j 1 (admLayer F s) s` (exists by `hns`);
layers below are sparse by `Nat.find_min`; then `Nat.find` on `p` of
"some eligible flower in layer `s` with petal size `p`" (exists since layer
`s` is not sparse: unfold, `push Not`); minimality gives the last clause
(`not_lt` on the eligibility). -/
theorem admChoose {j : ℕ} {F : Finset (Finset σ)} (hns : ¬ admSparse j F) :
    ∃ s, ∃ Z ⊆ admLayer F s, Z.Nonempty ∧ (admCore Z).Nonempty ∧ (admCore Z).card < s ∧
      admT j (s - (admCore Z).card) ≤ Z.card ∧
      (∀ s' < s, admLS j 1 (admLayer F s') s') ∧
      (∀ Z' ⊆ admLayer F s, Z'.Nonempty → (admCore Z').Nonempty → (admCore Z').card < s →
        s - (admCore Z').card < s - (admCore Z).card →
        (Z'.card : ℝ) < admT j (s - (admCore Z').card)) := by
  obtain ⟨s, hs, hmin⟩ : ∃ s, ¬ admLS j 1 (admLayer F s) s ∧
      ∀ s' < s, admLS j 1 (admLayer F s') s' := by
    have hex0 : ∃ s, ¬ admLS j 1 (admLayer F s) s := by
      by_contra hc
      exact hns (fun s => not_not.1 (not_exists.1 hc s))
    exact ⟨Nat.find hex0, Nat.find_spec hex0, fun s' hs' => not_not.1 (Nat.find_min hex0 hs')⟩
  have hex1 : ∃ m, ∃ Z ⊆ admLayer F s, Z.Nonempty ∧ (admCore Z).Nonempty ∧
      (admCore Z).card < s ∧ s - (admCore Z).card = m ∧ admT j m ≤ Z.card := by
    have hs' := hs
    simp only [admLS, not_forall, not_imp, not_lt, one_mul] at hs'
    obtain ⟨Z, hZ, hne, hcne, hlt, hT⟩ := hs'
    exact ⟨s - (admCore Z).card, Z, hZ, hne, hcne, hlt, rfl, hT⟩
  obtain ⟨Z, hZ, hne, hcne, hlt, hmeq, hT⟩ := Nat.find_spec hex1
  refine ⟨s, Z, hZ, hne, hcne, hlt, ?_, hmin, ?_⟩
  · rw [hmeq]; exact hT
  · intro Z' hZ' hne' hcne' hlt' hsm
    by_contra hc
    have hT' : admT j (s - (admCore Z').card) ≤ Z'.card := not_lt.1 hc
    have hlt2 : s - (admCore Z').card < Nat.find hex1 := by rw [← hmeq]; exact hsm
    exact Nat.find_min hex1 hlt2 ⟨Z', hZ', hne', hcne', hlt', rfl, hT'⟩

/-- The chosen layer has size at most 3 (rank 3: a nonempty `Z ⊆ F_s`). -/
theorem admLayer_le_three {F Z : Finset (Finset σ)} (hr : ∀ A ∈ F, A.card ≤ 3) {s : ℕ}
    (hZ : Z ⊆ admLayer F s) (hne : Z.Nonempty) : s ≤ 3 := by
  obtain ⟨A, hA⟩ := hne
  have := admMem_layer.1 (hZ hA)
  have := hr A this.1
  omega

/-- `τ(F) ≥ s - 1` when the layers below `s ≤ 3` are sparse. Proof:
`admTau_ge` with `m = s - 1`, `admLS_mono_c` (`1 ≤ 2`). -/
theorem admTau_ge_pred {j : ℕ} {F : Finset (Finset σ)} {s : ℕ} (hs : s ≤ 3)
    (hlow : ∀ s' < s, admLS j 1 (admLayer F s') s') : s - 1 ≤ admTau j F := by
  apply admTau_ge j F (by omega)
  intro s' _ hs'
  exact admLS_mono_c (by norm_num) (hlow s' (by omega))

/-! ## The two children (Lemma B.6) -/

/-- No member of a reduced `F` lies in the core of a flower `Z ⊆ F_s`.
Proof: `B ⊆ C ⊆ A` for `A ∈ Z`; reducedness gives `B = A`, so `A ⊆ C` and
`s = |A| ≤ |C| < s`. -/
theorem admNotSub_core {F Z : Finset (Finset σ)} (hF : admReduced F) {s : ℕ}
    (hZ : Z ⊆ admLayer F s) (hne : Z.Nonempty) (hCs : (admCore Z).card < s) :
    ∀ B ∈ F, ∀ S ∈ ({admCore Z} : Finset (Finset σ)), ¬ B ⊆ S := by
  intro B hB S hS hBS
  rw [Finset.mem_singleton] at hS
  subst hS
  obtain ⟨A, hA⟩ := hne
  have hAl := admMem_layer.1 (hZ hA)
  have hBA : B ⊆ A := hBS.trans (admCore_subset hA)
  have := hF A hAl.1 B hB hBA
  subst this
  have := Finset.card_le_card hBS
  omega

/-- No member of a reduced `F` lies in a petal. Proof: `B ⊆ A \ C ⊆ A`, so
`B = A` and `A ⊆ A \ C`, impossible as `C ⊆ A` is nonempty. -/
theorem admNotSub_petal {F Z : Finset (Finset σ)} (hF : admReduced F) {s : ℕ}
    (hZ : Z ⊆ admLayer F s) (hC : (admCore Z).Nonempty) :
    ∀ B ∈ F, ∀ S ∈ admPetals Z, ¬ B ⊆ S := by
  intro B hB S hS hBS
  unfold admPetals at hS
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hS
  have hAl := admMem_layer.1 (hZ hA)
  have hBA : B ⊆ A := hBS.trans Finset.sdiff_subset
  have := hF A hAl.1 B hB hBA
  subst this
  obtain ⟨x, hx⟩ := hC
  have hxB := admCore_subset hA hx
  have := hBS hxB
  exact (Finset.mem_sdiff.1 this).2 hx

-- proof of `admCoreChild_mu` by claude-haiku (fallback, compile round 1)
/-- The core child decreases `μ` by `w_c / 2`, `c = |C|`.
Proof: `admB5` with `Q = {C}`, `k = |C|`: `1 ≤ k` (nonempty core);
`k ≤ s - 1 ≤ τ` (`admTau_ge_pred`, `admLayer_le_three`); `hnew` by
`admNotSub_core`; the layer `F_c ∪ {C} = insert C F_c` is almost sparse by
`admLS_insert` (layer `c < s` is sparse). `Q.card = 1`. -/
theorem admCoreChild_mu {j h : ℕ} {F Z : Finset (Finset σ)} (hF : admReduced F)
    (hr : ∀ A ∈ F, A.card ≤ 3) {s : ℕ} (hZ : Z ⊆ admLayer F s) (hne : Z.Nonempty)
    (hC : (admCore Z).Nonempty) (hCs : (admCore Z).card < s)
    (hlow : ∀ s' < s, admLS j 1 (admLayer F s') s') :
    admMu j h (admReduce (F ∪ {admCore Z})) ≤ admMu j h F - admW j (admCore Z).card / 2 := by
  have hk1 : 1 ≤ (admCore Z).card := Finset.card_pos.2 hC
  have hs3 := admLayer_le_three hr hZ hne
  have hkτ : (admCore Z).card ≤ admTau j F := by
    have := admTau_ge_pred hs3 hlow
    omega
  have has : admLS j 2 (admLayer F (admCore Z).card ∪ {admCore Z}) (admCore Z).card := by
    rw [Finset.union_comm, ← Finset.insert_eq]
    exact admLS_insert (hlow _ hCs) (fun A hA => (admMem_layer.1 hA).2) (admCore Z)
  have key := admB5 (h := h) (Q := ({admCore Z} : Finset (Finset σ))) hF hk1 hkτ
    (fun S hS => by rw [Finset.mem_singleton.1 hS]) (admNotSub_core hF hZ hne hCs) has
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at key
  exact key

-- proof of `admPetalChild_mu` by claude-haiku (fallback, compile round 1)
/-- The petal child decreases `μ` by `A^4 / 48`.
Proof: `admB5` with `Q = petals Z`, `k = p = s - |C|` (`admPetal_card`):
`1 ≤ p ≤ s - 1 ≤ τ`; `hnew` by `admNotSub_petal`; almost sparsity of
`F_p ∪ petals` by `admLS_one` if `p = 1`, else `admLS_petal` (with `Ls = F_s`,
`Lp = F_p` sparse as `p < s`, and `hmin`). Then
`w_p/2 · |petals| = w_p/2 · |Z| ≥ w_p t_p / 2 = A^4/48`
(`admPetals_card`, `heli`, `admW_mul_T_self`). -/
theorem admPetalChild_mu {j h : ℕ} {F Z : Finset (Finset σ)} (hF : admReduced F)
    (hr : ∀ A ∈ F, A.card ≤ 3) {s : ℕ} (hZ : Z ⊆ admLayer F s) (hne : Z.Nonempty)
    (hC : (admCore Z).Nonempty) (hCs : (admCore Z).card < s)
    (heli : admT j (s - (admCore Z).card) ≤ Z.card)
    (hlow : ∀ s' < s, admLS j 1 (admLayer F s') s')
    (hmin : ∀ Z' ⊆ admLayer F s, Z'.Nonempty → (admCore Z').Nonempty → (admCore Z').card < s →
        s - (admCore Z').card < s - (admCore Z).card →
        (Z'.card : ℝ) < admT j (s - (admCore Z').card)) :
    admMu j h (admReduce (F ∪ admPetals Z)) ≤ admMu j h F - admA j ^ 4 / 48 := by
  have hs : ∀ A ∈ Z, A.card = s := fun A hA => (admMem_layer.1 (hZ hA)).2
  have hc1 : 1 ≤ (admCore Z).card := Finset.card_pos.2 hC
  have hs3 := admLayer_le_three hr hZ hne
  have hpos : 1 ≤ s - (admCore Z).card := by omega
  have hpτ : s - (admCore Z).card ≤ admTau j F := by
    have := admTau_ge_pred hs3 hlow
    omega
  have hsp : admLS j 1 (admLayer F (s - (admCore Z).card)) (s - (admCore Z).card) :=
    hlow _ (by omega)
  have has : admLS j 2 (admLayer F (s - (admCore Z).card) ∪ admPetals Z)
      (s - (admCore Z).card) :=
    admLS_petal (fun A hA => (admMem_layer.1 hA).2) hZ hne hC hCs
      (fun A hA => (admMem_layer.1 hA).2) hsp hmin
  have key := admB5 (h := h) (Q := admPetals Z) hF hpos hpτ
    (fun S hS => admPetal_card hs hS) (admNotSub_petal hF hZ hC) has
  rw [admPetals_card] at key
  have hw := admW_pos j (s - (admCore Z).card)
  have h1 : admW j (s - (admCore Z).card) * admT j (s - (admCore Z).card) ≤
      admW j (s - (admCore Z).card) * (Z.card : ℝ) :=
    mul_le_mul_of_nonneg_left heli hw.le
  have h2 := admW_mul_T_self j hpos
  linarith [key, h1, h2]

/-- The core child has smaller incidence length. Proof: `admInc_reduce_lt`
with `Q = {C}`: `C ⊆ A`, `C ≠ A` (card) for `A ∈ Z`; `inc {C} = |C| < s ≤ inc Z`
(`Finset.single_le_sum`). -/
theorem admCoreChild_inc {F Z : Finset (Finset σ)} {s : ℕ} (hZ : Z ⊆ admLayer F s)
    (hne : Z.Nonempty) (hCs : (admCore Z).card < s) :
    admInc (admReduce (F ∪ {admCore Z})) < admInc F := by
  apply admInc_reduce_lt (Z := Z) (fun A hA => (admMem_layer.1 (hZ hA)).1)
  · intro A hA
    refine ⟨admCore Z, Finset.mem_singleton_self _, admCore_subset hA, fun h => ?_⟩
    have := (admMem_layer.1 (hZ hA)).2
    rw [← h] at this; omega
  · obtain ⟨A, hA⟩ := hne
    unfold admInc
    rw [Finset.sum_singleton]
    have h1 := Finset.single_le_sum (f := fun B : Finset σ => B.card) (fun _ _ => Nat.zero_le _) hA
    have := (admMem_layer.1 (hZ hA)).2
    omega

/-- The petal child has smaller incidence length. Proof: `admInc_reduce_lt`
with `Q = petals Z`: `A \ C ⊆ A`, `≠ A` as `C` is nonempty; `inc petals =
|Z| (s - |C|) < |Z| s = inc Z` (`admPetal_card`, `admPetals_card`,
`Finset.sum_const_nat`). -/
theorem admPetalChild_inc {F Z : Finset (Finset σ)} {s : ℕ} (hZ : Z ⊆ admLayer F s)
    (hne : Z.Nonempty) (hC : (admCore Z).Nonempty) :
    admInc (admReduce (F ∪ admPetals Z)) < admInc F := by
  have hs : ∀ A ∈ Z, A.card = s := fun A hA => (admMem_layer.1 (hZ hA)).2
  apply admInc_reduce_lt (Z := Z) (fun A hA => (admMem_layer.1 (hZ hA)).1)
  · intro A hA
    refine ⟨A \ admCore Z, Finset.mem_image.2 ⟨A, hA, rfl⟩, Finset.sdiff_subset, fun h => ?_⟩
    obtain ⟨x, hx⟩ := hC
    have hxA := admCore_subset hA hx
    rw [← h] at hxA
    exact (Finset.mem_sdiff.1 hxA).2 hx
  · unfold admInc
    rw [Finset.sum_congr rfl (fun P hP => admPetal_card hs hP),
      Finset.sum_congr rfl (fun A hA => hs A hA), Finset.sum_const, Finset.sum_const,
      admPetals_card, smul_eq_mul, smul_eq_mul]
    have h1 : 0 < Z.card := Finset.card_pos.2 hne
    have h2 : 0 < (admCore Z).card := Finset.card_pos.2 hC
    obtain ⟨A, hA⟩ := hne
    have : (admCore Z).card ≤ s := (hs A hA) ▸ Finset.card_le_card (admCore_subset hA)
    apply Nat.mul_lt_mul_of_pos_left (by omega) h1

/-- Children only add subsets of members: (S4) step. -/
theorem admChild_sub {F Q : Finset (Finset σ)} (hQ : ∀ S ∈ Q, ∃ A₀ ∈ F, S ⊆ A₀) :
    ∀ A ∈ admReduce (F ∪ Q), ∃ A₀ ∈ F, A ⊆ A₀ := by
  intro A hA
  rcases Finset.mem_union.1 (admReduce_subset _ hA) with h | h
  · exact ⟨A, h, subset_refl A⟩
  · exact hQ A h

theorem admChild_up {F Q : Finset (Finset σ)} (X : Finset σ)
    (hX : HitsAll X (admReduce (F ∪ Q))) : HitsAll X F :=
  admHits_union_left ((admHits_reduce X _).1 hX)

theorem admChild_rank {F Q : Finset (Finset σ)} (hr : ∀ A ∈ F, A.card ≤ 3)
    (hQ : ∀ S ∈ Q, ∃ A₀ ∈ F, S ⊆ A₀) : ∀ A ∈ admReduce (F ∪ Q), A.card ≤ 3 := by
  intro A hA
  obtain ⟨A₀, hA₀, hsub⟩ := admChild_sub hQ A hA
  exact (Finset.card_le_card hsub).trans (hr A₀ hA₀)

/-! ## The branching step and the recursion -/

/-- One branching step on a reduced, non-sparse rank-3 family.
Proof: `admChoose`; `G₁ = reduce(F ∪ {C})`, `G₂ = reduce(F ∪ petals Z)`;
reduced (`admReduce_reduced`); rank (`admChild_rank`, with `admCore_subset`,
`admPetal_sub`); incidence (`admCoreChild_inc`, `admPetalChild_inc`); the bound
by `admB7` with `c = |C|` (`1 ≤ c < s ≤ 3`, `admLayer_le_three`),
`admCoreChild_mu`, `admPetalChild_mu`; split by `admHits_split` and
`admHits_reduce`; up by `admChild_up`; sub by `admChild_sub`. -/
theorem admBranch {j h : ℕ} (hj : 2 ≤ j) {F : Finset (Finset σ)} (hF : admReduced F)
    (hr : ∀ A ∈ F, A.card ≤ 3) (hns : ¬ admSparse j F) :
    ∃ G₁ G₂ : Finset (Finset σ), admReduced G₁ ∧ admReduced G₂ ∧
      (∀ A ∈ G₁, A.card ≤ 3) ∧ (∀ A ∈ G₂, A.card ≤ 3) ∧
      admInc G₁ < admInc F ∧ admInc G₂ < admInc F ∧
      (2 : ℝ) ^ (admMu j h G₁ / 2 ^ j) + (2 : ℝ) ^ (admMu j h G₂ / 2 ^ j) ≤
        (2 : ℝ) ^ (admMu j h F / 2 ^ j) ∧
      (∀ X : Finset σ, HitsAll X F → HitsAll X G₁ ∨ HitsAll X G₂) ∧
      (∀ X : Finset σ, HitsAll X G₁ → HitsAll X F) ∧
      (∀ X : Finset σ, HitsAll X G₂ → HitsAll X F) ∧
      (∀ A ∈ G₁, ∃ A₀ ∈ F, A ⊆ A₀) ∧ (∀ A ∈ G₂, ∃ A₀ ∈ F, A ⊆ A₀) := by
  obtain ⟨s, Z, hZ, hne, hC, hCs, heli, hlow, hmin⟩ := admChoose hns
  have hs3 := admLayer_le_three hr hZ hne
  have hZF : Z ⊆ F := hZ.trans (admLayer_subset F s)
  have hQ1 : ∀ S ∈ ({admCore Z} : Finset (Finset σ)), ∃ A₀ ∈ F, S ⊆ A₀ := by
    intro S hS
    rw [Finset.mem_singleton] at hS
    subst hS
    obtain ⟨A, hA⟩ := hne
    exact ⟨A, hZF hA, admCore_subset hA⟩
  have hQ2 : ∀ S ∈ admPetals Z, ∃ A₀ ∈ F, S ⊆ A₀ := by
    intro S hS
    obtain ⟨A, hA, hSA⟩ := admPetal_sub hS
    exact ⟨A, hZF hA, hSA⟩
  have hc1 : 1 ≤ (admCore Z).card := Finset.card_pos.2 hC
  refine ⟨admReduce (F ∪ {admCore Z}), admReduce (F ∪ admPetals Z),
    admReduce_reduced _, admReduce_reduced _, admChild_rank hr hQ1, admChild_rank hr hQ2,
    admCoreChild_inc hZ hne hCs, admPetalChild_inc hZ hne hC, ?_, ?_,
    admChild_up, admChild_up, admChild_sub hQ1, admChild_sub hQ2⟩
  · exact admB7 j (admCore Z).card hj hc1 (by omega) _ _ _
      (admCoreChild_mu hF hr hZ hne hC hCs hlow)
      (admPetalChild_mu hF hr hZ hne hC hCs heli hlow hmin)
  · intro X hX
    rcases admHits_split hZF hX with h1 | h1
    · exact Or.inl ((admHits_reduce X _).2 h1)
    · exact Or.inr ((admHits_reduce X _).2 h1)

/-- The recursion: every reduced rank-3 family has an output list of at most
`2^{μ(F)/2^j}` families.
Proof: induction on `n`. If no `X` with `|X| ≤ h` hits `F`: `[]`
(`admOut_nil`). Else if `F` is sparse: `[F]` (`admOut_single`, `1 ≤ 2^{μ/2^j}`
by `admMu_nonneg` and `Real.one_le_rpow`). Else `admBranch`, the induction
hypothesis on both children (incidence `< admInc F ≤ n + 1`), and
`admOut_append`. -/
theorem admRec {j h : ℕ} (hj : 2 ≤ j) :
    ∀ (n : ℕ) (F : Finset (Finset σ)), admInc F ≤ n → admReduced F →
      (∀ A ∈ F, A.card ≤ 3) → ∃ Fs, admOut F h j ((2 : ℝ) ^ (admMu j h F / 2 ^ j)) Fs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hF hr
  by_cases hex : ∃ X : Finset σ, X.card ≤ h ∧ HitsAll X F
  · obtain ⟨X, hXh, hX⟩ := hex
    by_cases hsp : admSparse j F
    · refine ⟨[F], admOut_single ?_ hsp hr⟩
      apply Real.one_le_rpow (by norm_num)
      exact div_nonneg (admMu_nonneg hXh hX) (by positivity)
    · obtain ⟨G₁, G₂, hr₁, hr₂, hk₁, hk₂, hi₁, hi₂, hb, hsplit, hu₁, hu₂, hs₁, hs₂⟩ :=
        admBranch (h := h) hj hF hr hsp
      obtain ⟨Fs₁, h₁⟩ := ih (admInc G₁) (by omega) G₁ le_rfl hr₁ hk₁
      obtain ⟨Fs₂, h₂⟩ := ih (admInc G₂) (by omega) G₂ le_rfl hr₂ hk₂
      exact ⟨Fs₁ ++ Fs₂, admOut_append h₁ h₂ hb hsplit hu₁ hu₂ hs₁ hs₂⟩
  · push Not at hex
    exact ⟨[], admOut_nil (by positivity) (fun X hX hH => hex X hX hH)⟩

/-- The existence half of `thm:sparsify`.
Proof: `admRec` on `admReduce F` (`admReduce_reduced`, `admReduce_rank`);
`admOut_mono` with `μ ≤ h` (`admMu_le`, `Real.rpow_le_rpow_of_exponent_le`,
division by `2^j > 0`); `admOut_of_reduce`; `admSparsifyOut_iff`. -/
theorem admSparsify_exists (F : Finset (Finset σ)) (h j : ℕ) (hj : 2 ≤ j)
    (hr : ∀ A ∈ F, A.card ≤ 3) : ∃ Fs, SparsifyOut F h j Fs := by
  obtain ⟨Fs, hFs⟩ := admRec (h := h) hj (admInc (admReduce F)) (admReduce F) le_rfl
    (admReduce_reduced F) (admReduce_rank hr)
  refine ⟨Fs, (admSparsifyOut_iff F h j Fs).2 (admOut_of_reduce (admOut_mono ?_ hFs))⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply div_le_div_of_nonneg_right (admMu_le j h _) (by positivity)

/-! ## The model -/

/-- The sparsification answer: a list meeting `SparsifyOut` if one exists. -/
noncomputable def admSpar {τ : Type} (F : Finset (Finset τ)) (h j : ℕ) :
    List (Finset (Finset τ)) :=
  if hx : ∃ Fs, SparsifyOut F h j Fs then Classical.choose hx else []

/-- The answers of the cost-0 model. -/
noncomputable def admEval {ι : Type} : DelOps ι → ι
  | .count N Γ forms => numV N Γ forms
  | .sparsify F h j => admSpar F h j
  | .approx G U => Classical.choose (admFvsMin_exists G U)
  | .step _ => ()

noncomputable def admModel : Model DelOps ℕ where
  evalQuery := fun q => admEval q
  cost := fun _ => 0

theorem admModel_afd : AFDAdmissible admModel := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro N Γ forms _
    rfl
  · intro b A
    refine ⟨0, fun N Γ forms W _ _ _ _ _ _ => ?_⟩
    show ((0 : ℕ) : ℝ) ≤ _
    simp only [Nat.cast_zero]
    positivity
  · intro τ F h j hj hr
    show SparsifyOut F h j (admSpar F h j)
    have hx : ∃ Fs, SparsifyOut F h j Fs := admSparsify_exists F h j hj hr
    unfold admSpar
    split
    · rename_i h1
      exact Classical.choose_spec h1
    · rename_i h1
      exact absurd hx h1
  · refine ⟨0, fun τ F h j _ => ?_⟩
    show ((0 : ℕ) : ℝ) ≤ _
    simp only [Nat.cast_zero]
    positivity
  · refine ⟨0, fun G => ?_⟩
    show ((0 : ℕ) : ℝ) ≤ _
    simp only [Nat.cast_zero]
    positivity
  · intro G U _
    have hs := Classical.choose_spec (admFvsMin_exists G U)
    refine ⟨hs.1, fun S hS => ?_⟩
    have := hs.2 S hS
    show (Classical.choose (admFvsMin_exists G U)).card ≤ 2 * S.card
    omega
  · refine ⟨0, fun G U => ?_⟩
    show ((0 : ℕ) : ℝ) ≤ _
    simp only [Nat.cast_zero]
    positivity

namespace Proved

theorem afdAdmissible_exists : ∃ M : Model DelOps ℕ, AFDAdmissible M := by
  exact ⟨admModel, admModel_afd⟩

theorem coreAdmissible_exists : ∃ M : Model DelOps ℕ, CoreAdmissible M := by
  exact ⟨admModel, admModel_afd.toCoreAdmissible⟩

end Proved

end SubexpDeletion
