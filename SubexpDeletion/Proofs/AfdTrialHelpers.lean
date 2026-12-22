module

public import SubexpDeletion.AFD
public import SubexpDeletion.Proofs.PdTrialHelpers
public import SubexpDeletion.Proofs.SamplingSum

@[expose] public section

/-!
# The structural trial of `sec:afd`: graph and finset facts

General facts used by `SubexpDeletion/Proofs/AfdTrialMain.lean` for
`afd_trial`. The trial is `structTrial G univ A₀ k q 0 ℓ stop pre` with
`q = afdQ (k + ℓ)`, `stop D = (ex(G - D) ≤ ℓ)`; the generic trial facts are
in `SubexpDeletion/Proofs/RandomizedTrial.lean` (prefix `rtr`).

Reused from the imports (do not restate):
* `pdt_edgesBetween_union_card`, `pdt_edgesBetween_mono`, `pdt_meet_card`,
  `pdt_rest_eq`, `pdt_B_sub` (`SubexpDeletion/Proofs/PdTrialHelpers.lean`,
  general in `U`; here `U = univ`),
* `MGraph.famInPi_mono` (`Π_r` is hereditary),
* `MGraph.sampling_sum` (`lem:sampling`, first inequality, with the excess),
* `sampling_prob`, `trial_prob`.

Notation in the docstrings: `κ = k + ℓ`, `A = A₀ \ D`, `X = V \ A₀` (the
fixed forest part), `Z` the marked set, `B = A ∪ Z`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-- `q = afdQ κ ≥ 32`.
Proof: `unfold afdQ afdLogQ logQ`; `2^5 ≤ 2^(max 5 _)` by
`Nat.pow_le_pow_right` and `le_max_left`. -/
theorem aft_afdQ_ge (κ : ℕ) : 32 ≤ afdQ κ := by
  unfold afdQ afdLogQ logQ
  exact (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _) : 2 ^ 5 ≤ _)

/-- The size arithmetic of a returned tuple: with `a = |A₀ \ D| ≤ 2κ`,
`z ≤ 2m` and `m ≤ q (k + a + ℓ)`, `q ≥ 2`, we get `a + z ≤ 7qκ`
(`a + z ≤ 2κ + 2q·3κ ≤ 7qκ`).
Proof: `q (k + a + ℓ) ≤ q (3κ)` (`Nat.mul_le_mul_left`, `omega` for
`k + a + ℓ ≤ 3(k+ℓ)`); `2κ ≤ qκ` (`Nat.mul_le_mul_right`); name `P = q * (k+ℓ)`,
rewrite `q * (3 * (k+ℓ)) = 3 * P` and `7 * q * (k+ℓ) = 7 * P` by `ring`; `omega`. -/
theorem aft_size_arith (k ℓ q a z m : ℕ) (ha : a ≤ 2 * (k + ℓ)) (hz : z ≤ 2 * m)
    (hm : m ≤ q * (k + a + ℓ)) (hq : 2 ≤ q) : a + z ≤ 7 * q * (k + ℓ) := by
  have h1 : q * (k + a + ℓ) ≤ q * (3 * (k + ℓ)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 * (k + ℓ) ≤ q * (k + ℓ) := Nat.mul_le_mul_right _ hq
  have e1 : q * (3 * (k + ℓ)) = 3 * (q * (k + ℓ)) := by ring
  have e2 : 7 * q * (k + ℓ) = 7 * (q * (k + ℓ)) := by ring
  omega

/-- `|B| ≤ 7qκ` for `B = (A₀ \ D) ∪ Z`, when `|A₀| ≤ 2κ`, `|Z| ≤ 2m`,
`m ≤ q (k + |A₀ \ D| + ℓ)` and `q ≥ 2`.
Proof: `card_union_le`; `|A₀ \ D| ≤ |A₀|` (`card_le_card sdiff_subset`);
then `aft_size_arith` with `a = |A₀ \ D|`, `z = |Z|`; `omega`. -/
theorem aft_B_card {n : ℕ} (A0 D Z : Finset (Fin n)) (k ℓ q m : ℕ)
    (hA0 : A0.card ≤ 2 * (k + ℓ)) (hZ : Z.card ≤ 2 * m)
    (hm : m ≤ q * (k + (A0 \ D).card + ℓ)) (hq : 2 ≤ q) :
    ((A0 \ D) ∪ Z).card ≤ 7 * q * (k + ℓ) := by
  have h1 := card_union_le (A0 \ D) Z
  have h2 : (A0 \ D).card ≤ A0.card := card_le_card sdiff_subset
  have h3 := aft_size_arith k ℓ q (A0 \ D).card Z.card m (by omega) hZ hm hq
  omega

/-- The attachment bound for `r = 0`: if a component `C` of `H - B` has
`att_A(C) ≤ (0+1)(q-1)` and `|E(C, Z)| ≤ 2·0 + 2`, then
`|E(C, A ∪ Z)| ≤ q + 1` (for `q ≥ 1`).
Proof: `pdt_edgesBetween_union_card` (`att` is `(edgesBetween C A).card`,
`unfold MGraph.att`) and `omega`. -/
theorem aft_att_bound (G : Graph) (C A Z : Finset (Fin G.n)) (q : ℕ) (hq : 1 ≤ q)
    (hatt : G.toM.att A C ≤ (0 + 1) * (q - 1))
    (hZ : (G.toM.edgesBetween C Z).card ≤ 2 * 0 + 2) :
    (G.toM.edgesBetween C (A ∪ Z)).card ≤ q + 1 := by
  have := pdt_edgesBetween_union_card G C A Z
  unfold MGraph.att at hatt
  omega

/-- `lem:sampling` with the excess, in `ℕ`: for pairwise disjoint connected
`W_i` missing `A`, and `ex(G - S₀) ≤ ℓ`,
`Σ_{i ∈ J} |E(W_i, A \ S₀)| ≤ |J| + |A| + ℓ` with `J = {i : W_i ∩ S₀ = ∅}`.
Proof: `G.toM.sampling_sum A S0 W hdisj hWA hconn` (an inequality in `ℤ`
with `|A \ S₀|` and `ex(G - S₀)`; if the filter's decidability instance
differs, use `convert` / `Finset.filter_congr_decidable`); `|A \ S₀| ≤ |A|`
(`card_le_card sdiff_subset`); combine with `hex` in `ℤ` and cast back
(`exact_mod_cast` / `omega` after `push_cast`). -/
theorem aft_sum_bound (G : Graph) (A S0 : Finset (Fin G.n)) (ℓ : ℕ) {m : ℕ}
    (W : Fin m → Finset (Fin G.n))
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i'))
    (hWA : ∀ i, Disjoint (W i) A)
    (hconn : ∀ i, ∀ u ∈ W i, ∀ v ∈ W i, (G.toM.adjGraph (W i)).Reachable u v)
    (hex : G.toM.excess (univ \ S0) ≤ ℓ) :
    ∑ i ∈ univ.filter (fun i => Disjoint (W i) S0), (G.toM.edgesBetween (W i) (A \ S0)).card ≤
      (univ.filter (fun i => Disjoint (W i) S0)).card + A.card + ℓ := by
  have h := G.toM.sampling_sum A S0 W hdisj hWA hconn
  have key : ((∑ i ∈ univ.filter (fun i => Disjoint (W i) S0),
      (G.toM.edgesBetween (W i) (A \ S0)).card : ℕ) : ℤ) ≤
      ((univ.filter (fun i => Disjoint (W i) S0)).card : ℤ) + (A \ S0).card +
        G.toM.excess (univ \ S0) := by convert h
  have h2 : ((A \ S0).card : ℤ) ≤ A.card := by exact_mod_cast card_le_card sdiff_subset
  have h3 : ((∑ i ∈ univ.filter (fun i => Disjoint (W i) S0),
      (G.toM.edgesBetween (W i) (A \ S0)).card : ℕ) : ℤ) ≤
      (((univ.filter (fun i => Disjoint (W i) S0)).card + A.card + ℓ : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  exact_mod_cast h3

/-- A budget-exhausting `D ⊆ S₀` with `|S₀| ≤ k` is `S₀`, so
`ex(G - D) ≤ ℓ`.
Proof: `eq_of_subset_of_card_le hDS (by omega)`, then `hS0.2`. -/
theorem aft_hsol (G : Graph) (D S0 : Finset (Fin G.n)) (k ℓ : ℕ) (hDS : D ⊆ S0)
    (hS0 : G.IsAFDSol k ℓ S0) (hDk : D.card = k) : G.toM.excess (univ \ D) ≤ ℓ := by
  rw [eq_of_subset_of_card_le hDS (by have := hS0.1; omega)]; exact hS0.2

end SubexpDeletion
