module

public import SubexpDeletion.PD
public import SubexpDeletion.Proofs.RandomizedTrial
public import SubexpDeletion.Proofs.FamilyHelpers
public import SubexpDeletion.Proofs.SamplingSumPf
public import SubexpDeletion.Proofs.SamplingProb
public import SubexpDeletion.Proofs.TrialProb
public import SubexpDeletion.Proofs.TrialSize

@[expose] public section

/-!
# `prop:pd-trial`: graph and finset facts

General facts used by `SubexpDeletion/Proofs/PdTrialMain.lean`. The generic
facts about the structural trial (tapes, one round, soundness, the
probability recursion, `markOf`) are in
`SubexpDeletion/Proofs/RandomizedTrial.lean` (prefix `rtr`).

Reused from the imports (do not restate):
* `MGraph.famInPi_mono` (`Π_r` is hereditary),
* `MGraph.sampling_sum_pf` (`lem:sampling`, the pseudoforest sum bound),
* `sampling_prob` (`lem:sampling`, the probability bound),
* `trial_prob` (`e^{-6k/q} ≤ (1 - 3/q)^k`), `trial_size`
  (`k + 1 + 2q(2k+1) ≤ 7kq`).

Notation in the docstrings: `A = A₀ \ D` (the modulator still in play),
`X = U \ A₀` (the fixed pseudoforest part), `Z` the marked set, and
`B = A ∪ Z`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-- `q = pdQ k ≥ 32`.
Proof: `unfold pdQ pdLogQ logQ`; `2^5 ≤ 2^(max 5 _)` by
`Nat.pow_le_pow_right` and `le_max_left`. -/
theorem pdt_pdQ_ge (k : ℕ) : 32 ≤ pdQ k := by
  unfold pdQ pdLogQ logQ
  exact (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _) : 2 ^ 5 ≤ _)

/-- The edges from `T` to `Y ∪ Z` are among those to `Y` and those to `Z`.
Proof: `edgesBetween T (Y ∪ Z) ⊆ edgesBetween T Y ∪ edgesBetween T Z`
(`unfold MGraph.edgesBetween`, `mem_filter`, `mem_union`, split the witness
`y ∈ Y ∪ Z`), then `card_le_card` and `card_union_le`. -/
theorem pdt_edgesBetween_union_card (G : Graph) (T Y Z : Finset (Fin G.n)) :
    (G.toM.edgesBetween T (Y ∪ Z)).card ≤
      (G.toM.edgesBetween T Y).card + (G.toM.edgesBetween T Z).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro e he
  unfold MGraph.edgesBetween at he ⊢
  simp only [mem_filter, mem_univ, true_and, mem_union] at he ⊢
  obtain ⟨x, hx, y, hy, h⟩ := he
  rcases hy with hy | hy
  · exact Or.inl ⟨x, hx, y, hy, h⟩
  · exact Or.inr ⟨x, hx, y, hy, h⟩

/-- `E(W, Y) ⊆ E(W, Y')` for `Y ⊆ Y'`, so the counts compare.
Proof: `card_le_card`; unfold `MGraph.edgesBetween`, `mem_filter`, the same
witnesses. -/
theorem pdt_edgesBetween_mono (G : Graph) (W : Finset (Fin G.n)) {Y Y' : Finset (Fin G.n)}
    (h : Y ⊆ Y') : (G.toM.edgesBetween W Y).card ≤ (G.toM.edgesBetween W Y').card := by
  apply card_le_card
  intro e he
  unfold MGraph.edgesBetween at he ⊢
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  obtain ⟨x, hx, y, hy, h'⟩ := he
  exact ⟨x, hx, y, h hy, h'⟩

/-- `H - B = X \ Z`: `(U \ D) \ ((A₀ \ D) ∪ Z) = (U \ A₀) \ Z` for `D ⊆ A₀ ⊆ U`.
Proof: `ext v`; `simp only [mem_sdiff, mem_union]`; case on `v ∈ A₀`, `v ∈ D`
(`D ⊆ A₀`); `tauto`. -/
theorem pdt_rest_eq {n : ℕ} (U A0 D Z : Finset (Fin n)) (hDA : D ⊆ A0) (hAU : A0 ⊆ U) :
    (U \ D) \ ((A0 \ D) ∪ Z) = (U \ A0) \ Z := by
  ext v
  have := @hDA v
  simp only [mem_sdiff, mem_union]
  tauto

/-- `B ⊆ V(H)`: `(A₀ \ D) ∪ Z ⊆ U \ D` for `A₀ ⊆ U` and `Z ⊆ U \ A₀`.
Proof: `union_subset`; `sdiff_subset_sdiff hAU le_rfl`; for `Z`, an element of
`U \ A₀` is in `U` and not in `D ⊆ A₀`. -/
theorem pdt_B_sub {n : ℕ} (U A0 D Z : Finset (Fin n)) (hDA : D ⊆ A0) (hAU : A0 ⊆ U)
    (hZ : Z ⊆ U \ A0) : (A0 \ D) ∪ Z ⊆ U \ D := by
  intro v hv
  have h1 := @hDA v
  have h2 := @hAU v
  have h3 := @hZ v
  simp only [mem_sdiff, mem_union] at hv h3 ⊢
  tauto

/-- `|B| ≤ 7kq`: with `|A₀| = k + 1`, `|Z| ≤ 2m` and `m ≤ q(k + |A₀ \ D| + 0)`,
`|B| ≤ |A₀ \ D| + |Z| ≤ (k+1) + 2q(2k+1) ≤ 7kq`.
Proof: `card_union_le`; `|A₀ \ D| ≤ |A₀| = k + 1` (`card_le_card sdiff_subset`);
`m ≤ q (2k + 1)` (`Nat.mul_le_mul_left`); `trial_size k q hk hq`; `nlinarith`/`omega`
after naming `q * (2*k+1)`. -/
theorem pdt_B_card {n : ℕ} (A0 D Z : Finset (Fin n)) (k q m : ℕ) (hA0 : A0.card = k + 1)
    (hZ : Z.card ≤ 2 * m) (hm : m ≤ q * (k + (A0 \ D).card + 0)) (hk : 1 ≤ k) (hq : 32 ≤ q) :
    ((A0 \ D) ∪ Z).card ≤ 7 * k * q := by
  have h1 := card_union_le (A0 \ D) Z
  have h2 : (A0 \ D).card ≤ k + 1 := hA0 ▸ card_le_card sdiff_subset
  have h3 : m ≤ q * (2 * k + 1) := hm.trans (Nat.mul_le_mul_left _ (by omega))
  have h4 := trial_size k q hk hq
  have : 2 * q * (2 * k + 1) = 2 * (q * (2 * k + 1)) := by ring
  omega

/-- The attachment bound for `r = 1`: if a component `C` of `H - B` has
`att_A(C) ≤ (1+1)(q-1)` and `|E(C, Z)| ≤ 2·1 + 2`, then `|E(C, A ∪ Z)| ≤ 2q + 2`
(for `q ≥ 1`).
Proof: `pdt_edgesBetween_union_card` (`att` is `(edgesBetween C A).card`,
`unfold MGraph.att`) and `omega`. -/
theorem pdt_att_bound (G : Graph) (C A Z : Finset (Fin G.n)) (q : ℕ) (hq : 1 ≤ q)
    (hatt : G.toM.att A C ≤ (1 + 1) * (q - 1))
    (hZ : (G.toM.edgesBetween C Z).card ≤ 2 * 1 + 2) :
    (G.toM.edgesBetween C (A ∪ Z)).card ≤ 2 * q + 2 := by
  have := pdt_edgesBetween_union_card G C A Z
  unfold MGraph.att at hatt
  omega

-- proof of `pdt_meet_card` by claude-haiku (fallback, compile round 1)
/-- Pairwise disjoint sets meeting `S` are at most `|S|` many.
Proof: choose for each `i` in the filter an element `f i ∈ W i ∩ S`
(`not_disjoint_iff`, `Classical.choose`); `f` is injective on the filter
(disjointness) and maps into `S`: `card_le_card_of_injOn`. -/
theorem pdt_meet_card {α : Type*} [DecidableEq α] {m : ℕ} (W : Fin m → Finset α) (S : Finset α)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i')) :
    (univ.filter (fun i => ¬ Disjoint (W i) S)).card ≤ S.card := by
  refine Finset.card_le_card_of_forall_subsingleton (r := fun i x => x ∈ W i) ?_ ?_
  · intro i hi
    obtain ⟨x, hxW, hxS⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
    exact ⟨x, hxS, hxW⟩
  · intro x _ i hi j hj
    by_contra hij
    have hWi : x ∈ W i := hi.2
    have hWj : x ∈ W j := hj.2
    exact Finset.disjoint_left.mp (hdisj i j hij) hWi hWj

/-- `G - (S₀ ∪ (V \ U)) = G[U \ S₀]`: `univ \ (S₀ ∪ (univ \ U)) = U \ S₀`.
Proof: `ext v; simp; tauto`. -/
theorem pdt_compl_eq {n : ℕ} (U S0 : Finset (Fin n)) : univ \ (S0 ∪ (univ \ U)) = U \ S0 := by
  ext v; simp; tauto

/-- For `W ⊆ U`, `W` misses `S₀ ∪ (V \ U)` iff it misses `S₀`.
Proof: `disjoint_union_right`; `W` is disjoint from `univ \ U` since `W ⊆ U`
(`disjoint_sdiff`-style, `Finset.disjoint_left`). -/
theorem pdt_disjoint_iff {n : ℕ} (U S0 W : Finset (Fin n)) (hW : W ⊆ U) :
    Disjoint W (S0 ∪ (univ \ U)) ↔ Disjoint W S0 := by
  rw [disjoint_union_right]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, disjoint_left.mpr fun v hv hv' => ?_⟩
    simp only [mem_sdiff, mem_univ, true_and] at hv'
    exact hv' (hW hv)

/-- For `A ⊆ U`: `A \ (S₀ ∪ (univ \ U)) = A \ S₀`.
Proof: `ext v; simp`; use `hA` for `v ∈ A → v ∈ U`; `tauto`. -/
theorem pdt_sdiff_compl {n : ℕ} (U S0 A : Finset (Fin n)) (hA : A ⊆ U) :
    A \ (S0 ∪ (univ \ U)) = A \ S0 := by
  ext v
  have := @hA v
  simp; tauto

/-- `lem:sampling`, the pseudoforest sum in `G[U]`: for pairwise disjoint
connected `W_i ⊆ U` missing `A ⊆ U`, and `G[U \ S₀]` a pseudoforest,
`Σ_{i ∈ J} |E(W_i, A \ S₀)| ≤ |J| + |A|` with `J = {i : W_i ∩ S₀ = ∅}`.
Proof: `MGraph.sampling_sum_pf` for `G.toM` with the set
`S = S₀ ∪ (univ \ U)` (its hypothesis by `pdt_compl_eq` and `hpf`); rewrite
the filter by `pdt_disjoint_iff` (`filter_congr`) and `A \ S` by
`pdt_sdiff_compl`; finally `|A \ S₀| ≤ |A|` (`card_le_card sdiff_subset`). -/
theorem pdt_sum_bound (G : Graph) (U A S0 : Finset (Fin G.n)) {m : ℕ}
    (W : Fin m → Finset (Fin G.n))
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i'))
    (hWA : ∀ i, Disjoint (W i) A)
    (hconn : ∀ i, ∀ u ∈ W i, ∀ v ∈ W i, (G.toM.adjGraph (W i)).Reachable u v)
    (hWU : ∀ i, W i ⊆ U) (hAU : A ⊆ U) (hpf : PiPD G (U \ S0)) :
    ∑ i ∈ univ.filter (fun i => Disjoint (W i) S0), (G.toM.edgesBetween (W i) (A \ S0)).card ≤
      (univ.filter (fun i => Disjoint (W i) S0)).card + A.card := by
  have hpf' : G.toM.InPi 1 (univ \ (S0 ∪ (univ \ U))) := by
    rw [pdt_compl_eq]; exact hpf
  have h := G.toM.sampling_sum_pf A (S0 ∪ (univ \ U)) W hdisj hWA hconn hpf'
  have hf : univ.filter (fun i => Disjoint (W i) (S0 ∪ (univ \ U))) =
      univ.filter (fun i => Disjoint (W i) S0) :=
    filter_congr (fun i _ => pdt_disjoint_iff U S0 (W i) (hWU i))
  rw [hf, pdt_sdiff_compl U S0 A hAU] at h
  have h2 : (A \ S0).card ≤ A.card := card_le_card sdiff_subset
  omega

/-- A budget-exhausting `D ⊆ S₀` with `|S₀| ≤ k` is `S₀`, so `G[U \ D]` is a
pseudoforest.
Proof: `eq_of_subset_of_card_le hDS (by omega)`, then `hpf`. -/
theorem pdt_hsol (G : Graph) (U D S0 : Finset (Fin G.n)) (k : ℕ) (hDS : D ⊆ S0)
    (hS0k : S0.card ≤ k) (hDk : D.card = k) (hpf : PiPD G (U \ S0)) : PiPD G (U \ D) := by
  rw [eq_of_subset_of_card_le hDS (by omega)]; exact hpf

end SubexpDeletion
