module

public import SubexpDeletion.Proofs.AfdTrialHelpers

@[expose] public section

/-!
# The structural trial of `sec:afd`: helpers and the assembled proof

The target `afd_trial` of `SubexpDeletion/AFD.lean` is restated as
`SubexpDeletion.Proved.afd_trial` and proved from the helpers below, the facts
of `SubexpDeletion/Proofs/AfdTrialHelpers.lean` and the generic trial facts of
`SubexpDeletion/Proofs/RandomizedTrial.lean`.

The trial is `structTrial G univ A₀ k q 0 ℓ stop pre` with
`q = afdQ (k + ℓ)`, `stop D = (ex(G - D) ≤ ℓ)`. Notation: `κ = k + ℓ`,
`A = A₀ \ D`, `X = V \ A₀`, `o = markOf G X A 0 q` (the marking at `D`),
`B = A ∪ o.Z`.

Lean versus the paper: the paper applies `lem:sampling` in `H = G - D` with
`S = S₀ \ D` and `ℓ' = ex(H - S)`; here it is applied in the whole graph
`G.toM` with `S = S₀` (`aft_sum_bound`), which gives the same `J`, the same
`b_i` (the witnesses and `A` miss `D`) and `ℓ' = ex(G - S₀) ≤ ℓ`. The
probability bound is stated for tapes of length `T ≥ rtrT0 G pre k`.
-/

open Finset Algolean.Algorithms Cslib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-- The marking at `D ⊆ A₀` is valid: `G - A₀` is a forest (`hA0`) and
`V \ A₀` misses `A₀ \ D`.
Proof: `rtr_markOf_valid` with `disjoint` from `sdiff` (`Finset.disjoint_left`,
`mem_sdiff`). -/
theorem aft_markValid (G : Graph) (A0 D : Finset (Fin G.n)) (q : ℕ)
    (hA0 : G.toM.InPi 0 (univ \ A0)) :
    MarkValid G (univ \ A0) (A0 \ D) 0 q (markOf G (univ \ A0) (A0 \ D) 0 q) := by
  apply rtr_markOf_valid G _ _ 0 q hA0
  rw [disjoint_left]
  intro v hv hv'
  exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hv').1

/-- A returned tuple has the properties of the AFD trial: with
`B = (A₀ \ D) ∪ Z`, `D ⊆ A₀`, `|A₀| ≤ 2κ` and at most `q (k + |A₀ \ D| + ℓ)`
witnesses: `B ⊆ V \ D`, `|B| ≤ 7qκ`, `G[(V \ D) \ B]` is a forest, and every
component of it has at most `q + 1` edges to `B`.
Proof: `MarkValid` from `aft_markValid`; `pdt_B_sub` with `U = univ`
(`subset_univ`, `Z ⊆ univ \ A₀`); `aft_B_card` (`q ≥ 2` from `aft_afdQ_ge`);
rewrite `(univ \ D) \ B` with `pdt_rest_eq` (`subset_univ`), then
`MGraph.famInPi_mono` from `hA0` (`sdiff_subset`) and, for the components,
the last clause of `MarkValid` with `aft_att_bound` (`q ≥ 1`). -/
theorem aft_tuple_ok (G : Graph) (k ℓ : ℕ) (A0 D : Finset (Fin G.n))
    (hA0 : G.toM.InPi 0 (univ \ A0)) (hcard : A0.card ≤ 2 * (k + ℓ)) (hDA : D ⊆ A0)
    (hm : (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).m ≤
      afdQ (k + ℓ) * (k + (A0 \ D).card + ℓ)) :
    (A0 \ D) ∪ (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).Z ⊆ univ \ D ∧
      ((A0 \ D) ∪ (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).Z).card ≤
        7 * afdQ (k + ℓ) * (k + ℓ) ∧
      G.toM.InPi 0 ((univ \ D) \ ((A0 \ D) ∪ (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).Z)) ∧
      ∀ w ∈ (univ \ D) \ ((A0 \ D) ∪ (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).Z),
        (G.toM.edgesBetween
          (G.toM.compVerts
            ((univ \ D) \ ((A0 \ D) ∪ (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).Z)) w)
          ((A0 \ D) ∪ (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).Z)).card ≤
            afdQ (k + ℓ) + 1 := by
  obtain ⟨hW, hdisj, hZ, hWi, hZm, hcomp⟩ := aft_markValid G A0 D (afdQ (k + ℓ)) hA0
  have hq := aft_afdQ_ge (k + ℓ)
  rw [pdt_rest_eq univ A0 D _ hDA (subset_univ _)]
  refine ⟨pdt_B_sub univ A0 D _ hDA (subset_univ _) hZ,
    aft_B_card A0 D _ k ℓ (afdQ (k + ℓ)) _ hcard hZm hm (by omega),
    G.toM.famInPi_mono hA0 sdiff_subset, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hcomp w hw
  exact aft_att_bound G _ _ _ (afdQ (k + ℓ)) (by omega) h1 h2

/-- Soundness of the trial for every tape (first half of `afd_trial`).
Proof: `rtr_struct_sound` with `U = univ`, `r = 0`, `e = ℓ`; generalise the
result and case on it: a solution is `⟨hDA, ⟨hDk, hstop⟩⟩`; a tuple is
`aft_tuple_ok` (after `subst` of `B`); failure is `trivial`. -/
theorem aft_sound (M : Model DelOps ℕ) (G : Graph) (k ℓ : ℕ) (A0 : Finset (Fin G.n))
    (pre : List ℕ) (hA0 : G.toM.InPi 0 (univ \ A0)) (hcard : A0.card ≤ 2 * (k + ℓ)) :
    ∀ (T : ℕ) (ρ : Tape T),
      match (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
          (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre).eval (withTape M ρ) with
      | .sol D => D ⊆ A0 ∧ G.IsAFDSol k ℓ D
      | .tuple D B => D ⊆ A0 ∧ D.card < k ∧ B ⊆ univ \ D ∧
          B.card ≤ 7 * afdQ (k + ℓ) * (k + ℓ) ∧ G.toM.InPi 0 ((univ \ D) \ B) ∧
          ∀ w ∈ (univ \ D) \ B,
            (G.toM.edgesBetween (G.toM.compVerts ((univ \ D) \ B) w) B).card ≤ afdQ (k + ℓ) + 1
      | .fail => True := by
  intro T ρ
  have h := rtr_struct_sound M G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre ρ
  generalize (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre).eval (withTape M ρ) = res at h ⊢
  cases res with
  | sol D => exact ⟨h.1, h.2.1, h.2.2⟩
  | tuple D B =>
    obtain ⟨hDA, hDk, rfl, hm⟩ := h
    exact ⟨hDA, hDk, aft_tuple_ok G k ℓ A0 D hA0 hcard hDA hm⟩
  | fail => trivial

/-- `lem:sampling` at a round of the trial: while the witness bound
`q (k + |A₀ \ D| + ℓ) < m` holds, for a solution `S₀` (`|S₀| ≤ k`,
`ex(G - S₀) ≤ ℓ`), `(1/m) Σ_i b_i / a_i < 3/q`, with `a_i = att(W_i)` and
`b_i = |E(W_i, A \ S₀)|`.
Proof: `sampling_prob m k |A| ℓ q J a b` with `J = {i : W_i ∩ S₀ = ∅}`:
`q ≥ 32` (`aft_afdQ_ge`); `a_i ≥ q` and the facts on the `W_i` from
`aft_markValid`; `b_i ≤ a_i` by `pdt_edgesBetween_mono` (`sdiff_subset`);
`|univ \ J| ≤ |S₀| ≤ k` by `pdt_meet_card` (`univ \ filter p = filter ¬p`);
the sum by `aft_sum_bound` (`W_i ⊆ V \ A₀` misses `A`). -/
theorem aft_sampling (G : Graph) (k ℓ : ℕ) (A0 D S0 : Finset (Fin G.n))
    (hA0 : G.toM.InPi 0 (univ \ A0)) (hS0 : G.IsAFDSol k ℓ S0)
    (hm : afdQ (k + ℓ) * (k + (A0 \ D).card + ℓ) <
      (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).m) :
    (1 / ((markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).m : ℝ)) *
        ∑ i, ((G.toM.edgesBetween ((markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).W i)
          ((A0 \ D) \ S0)).card : ℝ) /
          (G.toM.att (A0 \ D) ((markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).W i) : ℝ) <
      3 / (afdQ (k + ℓ) : ℝ) := by
  obtain ⟨hW, hdisj, hZ, hWi, hZm, hcomp⟩ := aft_markValid G A0 D (afdQ (k + ℓ)) hA0
  set o := markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))
  have hWA : ∀ i, Disjoint (o.W i) (A0 \ D) := fun i =>
    disjoint_left.mpr fun v hv hv' => (mem_sdiff.mp (hW i hv)).2 (mem_sdiff.mp hv').1
  apply sampling_prob o.m k (A0 \ D).card ℓ (afdQ (k + ℓ))
    (univ.filter (fun i => Disjoint (o.W i) S0))
    (fun i => G.toM.att (A0 \ D) (o.W i))
    (fun i => (G.toM.edgesBetween (o.W i) ((A0 \ D) \ S0)).card)
    (aft_afdQ_ge (k + ℓ)) (fun i => (hWi i).2.2)
    (fun i => pdt_edgesBetween_mono G _ sdiff_subset)
  · have : univ \ univ.filter (fun i => Disjoint (o.W i) S0) =
        univ.filter (fun i => ¬ Disjoint (o.W i) S0) := by
      ext i; simp
    rw [this]
    exact (pdt_meet_card o.W S0 hdisj).trans hS0.1
  · have := aft_sum_bound G (A0 \ D) S0 ℓ o.W hdisj hWA (fun i => (hWi i).2.1) hS0.2
    simpa using this
  · exact hm

/-- One round draws a vertex of `S₀` on at least a `1 - 3/q` fraction of the
tapes of length `T ≥ rtrT0 G pre k` (the `hstep` of `rtr_struct_prob`).
Proof: `rtr_pick_prob_markOf` (`U = univ`, `hA0`, `q ≥ 1`) gives the fraction
`1 - (1/m) Σ b_i/a_i`, and `aft_sampling` gives `1 - 3/q ≤` it; multiply by
`|Tape| ≥ 0`. -/
theorem aft_hstep (G : Graph) (k ℓ : ℕ) (A0 S0 : Finset (Fin G.n)) (pre : List ℕ)
    (hA0 : G.toM.InPi 0 (univ \ A0)) (hS0 : G.IsAFDSol k ℓ S0) (T : ℕ)
    (hT : rtrT0 G pre k ≤ T) (D : Finset (Fin G.n)) (hDk : D.card < k)
    (hm : afdQ (k + ℓ) * (k + (A0 \ D).card + ℓ) <
      (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))).m) :
    (1 - 3 / (afdQ (k + ℓ) : ℝ)) * (Fintype.card (Tape T) : ℝ) ≤
      ((univ.filter (fun ρ : Tape T => ∃ y ∈ S0,
        rtrPickO G (A0 \ D) (markOf G (univ \ A0) (A0 \ D) 0 (afdQ (k + ℓ))) D.card pre ρ =
          some y)).card : ℝ) := by
  have h1 := rtr_pick_prob_markOf G univ A0 D S0 k (afdQ (k + ℓ)) 0 ℓ pre T hA0
    (by have := aft_afdQ_ge (k + ℓ); omega) hDk.le hm hT
  have h2 := aft_sampling G k ℓ A0 D S0 hA0 hS0 hm
  have hc : (0 : ℝ) ≤ (Fintype.card (Tape T) : ℝ) := Nat.cast_nonneg _
  refine le_trans ?_ h1
  apply mul_le_mul_of_nonneg_right _ hc
  linarith

/-- The probability half of `afd_trial`.
Proof: `T₀ = rtrT0 G pre k`; `trial_prob` gives `e^{-6k/q} ≤ (1 - 3/q)^k`;
`rtr_struct_prob` with `p = 1 - 3/q`, `hstep` from `aft_hstep` and `hsol`
from `aft_hsol`; the event `rtrGood S0` is the `match` of the statement
(`generalize` the result, `cases res <;> rfl`). -/
theorem aft_prob (M : Model DelOps ℕ) (G : Graph) (k ℓ : ℕ) (A0 : Finset (Fin G.n))
    (pre : List ℕ) (hA0 : G.toM.InPi 0 (univ \ A0)) :
    ∀ S0 : Finset (Fin G.n), G.IsAFDSol k ℓ S0 →
      ∃ T₀, ∀ T ≥ T₀, Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤
        tapeProb T (fun ρ =>
          match (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
              (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre).eval (withTape M ρ) with
          | .sol _ => True
          | .tuple D _ => D ⊆ S0
          | .fail => False) := by
  intro S0 hS0
  refine ⟨rtrT0 G pre k, fun T hT => ?_⟩
  have hq : (32 : ℝ) ≤ (afdQ (k + ℓ) : ℝ) := by exact_mod_cast aft_afdQ_ge (k + ℓ)
  have hq0 : (0 : ℝ) < (afdQ (k + ℓ) : ℝ) := by linarith
  have h1 := trial_prob (afdQ (k + ℓ) : ℝ) hq k
  have hp0 : (0 : ℝ) ≤ 1 - 3 / (afdQ (k + ℓ) : ℝ) := by
    rw [sub_nonneg, div_le_one hq0]; linarith
  have hp1 : 1 - 3 / (afdQ (k + ℓ) : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 3 / (afdQ (k + ℓ) : ℝ) := by positivity
    linarith
  have h2 := rtr_struct_prob M G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre S0
    (1 - 3 / (afdQ (k + ℓ) : ℝ)) hp0 hp1 T
    (fun D hDA hDS hDk hm => aft_hstep G k ℓ A0 S0 pre hA0 hS0 T hT D hDk hm)
    (fun D hDA hDS hDk => aft_hsol G D S0 k ℓ hDS hS0 hDk)
  refine h1.trans (h2.trans_eq ?_)
  congr 1
  funext ρ
  generalize (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre).eval (withTape M ρ) = res
  cases res <;> rfl

namespace Proved

/-- The structural trial of `sec:afd`. For a forest modulator `A₀` with
`|A₀| ≤ 2κ`, for every model and every tape: a returned `D` is a solution
inside `A₀`; a returned tuple `(D, B)` has `D ⊆ A₀`, `|D| < k`,
`B ⊆ V \ D`, `|B| ≤ 7qκ`, `H - B` a forest and at most `q + 1` edges from
every outside tree to `B` (`H = G - D`). For every solution `S₀`, on at least
an `e^{-6k/q}` fraction of long enough tapes the trial returns a solution or a
tuple with `D ⊆ S₀`. -/
theorem afd_trial (M : Model DelOps ℕ) (G : Graph) (k ℓ : ℕ) (A0 : Finset (Fin G.n))
    (pre : List ℕ) (hA0 : G.toM.InPi 0 (univ \ A0)) (hcard : A0.card ≤ 2 * (k + ℓ)) :
    (∀ (T : ℕ) (ρ : Tape T),
      match (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
          (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre).eval (withTape M ρ) with
      | .sol D => D ⊆ A0 ∧ G.IsAFDSol k ℓ D
      | .tuple D B => D ⊆ A0 ∧ D.card < k ∧ B ⊆ univ \ D ∧
          B.card ≤ 7 * afdQ (k + ℓ) * (k + ℓ) ∧ G.toM.InPi 0 ((univ \ D) \ B) ∧
          ∀ w ∈ (univ \ D) \ B,
            (G.toM.edgesBetween (G.toM.compVerts ((univ \ D) \ B) w) B).card ≤ afdQ (k + ℓ) + 1
      | .fail => True) ∧
    ∀ S0 : Finset (Fin G.n), G.IsAFDSol k ℓ S0 →
      ∃ T₀, ∀ T ≥ T₀, Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤
        tapeProb T (fun ρ =>
          match (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
              (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre).eval (withTape M ρ) with
          | .sol _ => True
          | .tuple D _ => D ⊆ S0
          | .fail => False) := by
  exact ⟨aft_sound M G k ℓ A0 pre hA0 hcard, aft_prob M G k ℓ A0 pre hA0⟩

end Proved

end SubexpDeletion
