module

public import SubexpDeletion.Proofs.PdTrialHelpers

@[expose] public section

/-!
# `prop:pd-trial`: helpers and the assembled proof

The target `pd_trial` of `SubexpDeletion/PD.lean` is restated as
`SubexpDeletion.Proved.pd_trial` and proved from the helpers below, the facts
of `SubexpDeletion/Proofs/PdTrialHelpers.lean` and the generic trial facts of
`SubexpDeletion/Proofs/RandomizedTrial.lean`.

The trial is `structTrial G U A₀ k q 1 0 stop pre` with `q = pdQ k`,
`stop D = PiPD G (U \ D)`. Notation: `A = A₀ \ D`, `X = U \ A₀`,
`o = markOf G X A 1 q` (the marking at `D`), `B = A ∪ o.Z`.

Lean versus the paper: the paper applies `lem:sampling` in `H = G - D` with
`S = S₀ \ D`; here it is applied in the whole graph `G.toM` with
`S = S₀ ∪ (V \ U)` (`pdt_sum_bound`), which has the same `J` and the same
`b_i` since the witnesses and `A` lie in `U`. The probability bound is stated
for tapes of length `T ≥ rtrT0 G pre k`.
-/

open Finset Algolean.Algorithms Cslib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-- The marking at `D ⊆ A₀` is valid: `G[U \ A₀]` is a pseudoforest
(`hpre.2.2`, `PiPD` unfolds to `G.toM.InPi 1`) and `U \ A₀` misses `A₀ \ D`.
Proof: `rtr_markOf_valid` with `disjoint` from `sdiff` (`Finset.disjoint_left`,
`mem_sdiff`). -/
theorem pdt_markValid (G : Graph) (U A0 D : Finset (Fin G.n)) (k q : ℕ)
    (hpre : CompPre PiPD G U A0 k) :
    MarkValid G (U \ A0) (A0 \ D) 1 q (markOf G (U \ A0) (A0 \ D) 1 q) := by
  apply rtr_markOf_valid G _ _ 1 q hpre.2.2
  rw [disjoint_left]
  intro v hv hv'
  exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hv').1

/-- A returned tuple has the properties of `prop:pd-trial`: with
`B = (A₀ \ D) ∪ Z`, `D ⊆ A₀`, `|D| < k` and at most `q (k + |A₀ \ D| + 0)`
witnesses: `B ⊆ U \ D`, `|B| ≤ 7kq`, `G[(U \ D) \ B]` is a pseudoforest, and
every component of it has at most `2q + 2` edges to `B`.
Proof: `MarkValid` from `pdt_markValid`; `pdt_B_sub` (`Z ⊆ U \ A₀`);
`pdt_B_card` (`hpre.2.1`, `|Z| ≤ 2m`, `k ≥ 1` from `|D| < k`, `pdt_pdQ_ge`);
rewrite `(U \ D) \ B` with `pdt_rest_eq` (`hpre.1`), then
`MGraph.famInPi_mono` from `hpre.2.2` (`sdiff_subset`) and, for the components,
the last clause of `MarkValid` with `pdt_att_bound` (`q ≥ 1`). -/
theorem pdt_tuple_ok (G : Graph) (U A0 D : Finset (Fin G.n)) (k : ℕ)
    (hpre : CompPre PiPD G U A0 k) (hDA : D ⊆ A0) (hDk : D.card < k)
    (hm : (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).m ≤ pdQ k * (k + (A0 \ D).card + 0)) :
    (A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).Z ⊆ U \ D ∧
      ((A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).Z).card ≤ 7 * k * pdQ k ∧
      PiPD G ((U \ D) \ ((A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).Z)) ∧
      ∀ w ∈ (U \ D) \ ((A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).Z),
        (G.toM.edgesBetween
          (G.toM.compVerts ((U \ D) \ ((A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).Z)) w)
          ((A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).Z)).card ≤ 2 * pdQ k + 2 := by
  obtain ⟨hW, hdisj, hZ, hWi, hZm, hcomp⟩ := pdt_markValid G U A0 D k (pdQ k) hpre
  have hq := pdt_pdQ_ge k
  rw [pdt_rest_eq U A0 D _ hDA hpre.1]
  refine ⟨pdt_B_sub U A0 D _ hDA hpre.1 hZ,
    pdt_B_card A0 D _ k (pdQ k) _ hpre.2.1 hZm hm (by omega) hq,
    G.toM.famInPi_mono hpre.2.2 sdiff_subset, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hcomp w hw
  exact pdt_att_bound G _ _ _ (pdQ k) (by omega) h1 h2

/-- Soundness of the trial for every tape (first half of `prop:pd-trial`). -/
theorem pdt_sound (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
    (pre : List ℕ) (hpre : CompPre PiPD G U A0 k) :
    ∀ (T : ℕ) (ρ : Tape T),
      match (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
          (withTape M ρ) with
      | .sol D => D ⊆ A0 ∧ D.card ≤ k ∧ PiPD G (U \ D)
      | .tuple D B => D ⊆ A0 ∧ D.card < k ∧ B ⊆ U \ D ∧ B.card ≤ 7 * k * pdQ k ∧
          PiPD G ((U \ D) \ B) ∧
          ∀ w ∈ (U \ D) \ B,
            (G.toM.edgesBetween (G.toM.compVerts ((U \ D) \ B) w) B).card ≤ 2 * pdQ k + 2
      | .fail => True := by
  intro T ρ
  have h := rtr_struct_sound M G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre ρ
  generalize (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
    (withTape M ρ) = res at h ⊢
  cases res with
  | sol D => exact h
  | tuple D B =>
    obtain ⟨hDA, hDk, rfl, hm⟩ := h
    exact ⟨hDA, hDk, pdt_tuple_ok G U A0 D k hpre hDA hDk hm⟩
  | fail => trivial

/-- `lem:sampling` at a round of the trial: while `D ⊆ A₀` and the witness
bound `q (k + |A₀ \ D| + 0) < m` holds, for a solution `S₀ ⊆ U` with
`|S₀| ≤ k`, `(1/m) Σ_i b_i / a_i < 3/q`, with `a_i = att(W_i)` and
`b_i = |E(W_i, A \ S₀)|`.
Proof: `sampling_prob m k |A| 0 q J a b` with `J = {i : W_i ∩ S₀ = ∅}`:
`q ≥ 32` (`pdt_pdQ_ge`); `a_i ≥ q` and the facts on the `W_i` from
`pdt_markValid`; `b_i ≤ a_i` by `pdt_edgesBetween_mono` (`sdiff_subset`);
`|univ \ J| ≤ |S₀| ≤ k` by `pdt_meet_card` (`univ \ filter p = filter ¬p`,
`filter_not`); the sum by `pdt_sum_bound` (`W_i ⊆ U \ A₀ ⊆ U`, `A ⊆ A₀ ⊆ U`,
`W_i ∩ A = ∅`). -/
theorem pdt_sampling (G : Graph) (U A0 D S0 : Finset (Fin G.n)) (k : ℕ)
    (hpre : CompPre PiPD G U A0 k) (hS0k : S0.card ≤ k) (hpf : PiPD G (U \ S0))
    (hm : pdQ k * (k + (A0 \ D).card + 0) < (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).m) :
    (1 / ((markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).m : ℝ)) *
        ∑ i, ((G.toM.edgesBetween ((markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).W i)
          ((A0 \ D) \ S0)).card : ℝ) /
          (G.toM.att (A0 \ D) ((markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).W i) : ℝ) <
      3 / (pdQ k : ℝ) := by
  obtain ⟨hW, hdisj, hZ, hWi, hZm, hcomp⟩ := pdt_markValid G U A0 D k (pdQ k) hpre
  set o := markOf G (U \ A0) (A0 \ D) 1 (pdQ k)
  have hWU : ∀ i, o.W i ⊆ U := fun i => (hW i).trans sdiff_subset
  have hWA : ∀ i, Disjoint (o.W i) (A0 \ D) := fun i =>
    disjoint_left.mpr fun v hv hv' => (mem_sdiff.mp (hW i hv)).2 (mem_sdiff.mp hv').1
  have hAU : A0 \ D ⊆ U := sdiff_subset.trans hpre.1
  apply sampling_prob o.m k (A0 \ D).card 0 (pdQ k) (univ.filter (fun i => Disjoint (o.W i) S0))
    (fun i => G.toM.att (A0 \ D) (o.W i)) (fun i => (G.toM.edgesBetween (o.W i) ((A0 \ D) \ S0)).card)
    (pdt_pdQ_ge k) (fun i => (hWi i).2.2)
    (fun i => pdt_edgesBetween_mono G _ sdiff_subset)
  · have : univ \ univ.filter (fun i => Disjoint (o.W i) S0) =
        univ.filter (fun i => ¬ Disjoint (o.W i) S0) := by
      ext i; simp
    rw [this]
    exact (pdt_meet_card o.W S0 hdisj).trans hS0k
  · have := pdt_sum_bound G U (A0 \ D) S0 o.W hdisj hWA (fun i => (hWi i).2.1) hWU hAU hpf
    simpa using this
  · exact hm

/-- One round draws a vertex of `S₀` on at least a `1 - 3/q` fraction of the
tapes of length `T ≥ rtrT0 G pre k` (the `hstep` of `rtr_struct_prob`).
Proof: `rtr_pick_prob_markOf` (`hpre.2.2`, `q ≥ 1`) gives the fraction
`1 - (1/m) Σ b_i/a_i`, and `pdt_sampling` gives `1 - 3/q ≤` it; multiply by
`|Tape| ≥ 0`. -/
theorem pdt_hstep (G : Graph) (U A0 S0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ)
    (hpre : CompPre PiPD G U A0 k) (hS0k : S0.card ≤ k) (hpf : PiPD G (U \ S0)) (T : ℕ)
    (hT : rtrT0 G pre k ≤ T) (D : Finset (Fin G.n)) (hDk : D.card < k)
    (hm : pdQ k * (k + (A0 \ D).card + 0) < (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)).m) :
    (1 - 3 / (pdQ k : ℝ)) * (Fintype.card (Tape T) : ℝ) ≤
      ((univ.filter (fun ρ : Tape T => ∃ y ∈ S0,
        rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) 1 (pdQ k)) D.card pre ρ = some y)).card :
          ℝ) := by
  have hq : (32 : ℝ) ≤ (pdQ k : ℝ) := by exact_mod_cast pdt_pdQ_ge k
  have h1 := rtr_pick_prob_markOf G U A0 D S0 k (pdQ k) 1 0 pre T hpre.2.2
    (by have := pdt_pdQ_ge k; omega) hDk.le hm hT
  have h2 := pdt_sampling G U A0 D S0 k hpre hS0k hpf hm
  have hc : (0 : ℝ) ≤ (Fintype.card (Tape T) : ℝ) := Nat.cast_nonneg _
  refine le_trans ?_ h1
  apply mul_le_mul_of_nonneg_right _ hc
  linarith

/-- The probability half of `prop:pd-trial`. -/
theorem pdt_prob (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
    (pre : List ℕ) (hpre : CompPre PiPD G U A0 k) :
    ∀ S0 : Finset (Fin G.n), S0 ⊆ U → S0.card ≤ k → PiPD G (U \ S0) →
      ∃ T₀, ∀ T ≥ T₀, Real.exp (-6 * (k : ℝ) / pdQ k) ≤
        tapeProb T (fun ρ =>
          match (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
              (withTape M ρ) with
          | .sol _ => True
          | .tuple D _ => D ⊆ S0
          | .fail => False) := by
  intro S0 hS0U hS0k hpf
  refine ⟨rtrT0 G pre k, fun T hT => ?_⟩
  have hq : (32 : ℝ) ≤ (pdQ k : ℝ) := by exact_mod_cast pdt_pdQ_ge k
  have hq0 : (0 : ℝ) < (pdQ k : ℝ) := by linarith
  have h1 := trial_prob (pdQ k : ℝ) hq k
  have hp0 : (0 : ℝ) ≤ 1 - 3 / (pdQ k : ℝ) := by
    rw [sub_nonneg, div_le_one hq0]; linarith
  have hp1 : 1 - 3 / (pdQ k : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 3 / (pdQ k : ℝ) := by positivity
    linarith
  have h2 := rtr_struct_prob M G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre S0
    (1 - 3 / (pdQ k : ℝ)) hp0 hp1 T
    (fun D hDA hDS hDk hm => pdt_hstep G U A0 S0 k pre hpre hS0k hpf T hT D hDk hm)
    (fun D hDA hDS hDk => pdt_hsol G U D S0 k hDS hS0k hDk hpf)
  refine h1.trans (h2.trans_eq ?_)
  congr 1
  funext ρ
  generalize (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
    (withTape M ρ) = res
  cases res <;> rfl

namespace Proved

/-- `prop:pd-trial`. For a compression input (`|A₀| = k + 1`,
`G[U \ A₀] ∈ Π_1`), for every model and every tape: a returned solution `D`
is a solution of `G[U]` inside `A₀`; a returned tuple `(D, B)` has
`D ⊆ A₀`, `|D| < k`, `B ⊆ U \ D`, `|B| ≤ 7kq`, `H - B ∈ Π_1` and at most
`2q + 2` edges from every component of `H - B` to `B` (`H = G[U \ D]`).
For every solution `S0` of `G[U]` with `|S0| ≤ k`, on at least an
`e^{-6k/q}` fraction of long enough tapes the trial returns a solution or a
tuple with `D ⊆ S0`. -/
theorem pd_trial (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
    (pre : List ℕ) (hpre : CompPre PiPD G U A0 k) :
    (∀ (T : ℕ) (ρ : Tape T),
      match (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
          (withTape M ρ) with
      | .sol D => D ⊆ A0 ∧ D.card ≤ k ∧ PiPD G (U \ D)
      | .tuple D B => D ⊆ A0 ∧ D.card < k ∧ B ⊆ U \ D ∧ B.card ≤ 7 * k * pdQ k ∧
          PiPD G ((U \ D) \ B) ∧
          ∀ w ∈ (U \ D) \ B,
            (G.toM.edgesBetween (G.toM.compVerts ((U \ D) \ B) w) B).card ≤ 2 * pdQ k + 2
      | .fail => True) ∧
    ∀ S0 : Finset (Fin G.n), S0 ⊆ U → S0.card ≤ k → PiPD G (U \ S0) →
      ∃ T₀, ∀ T ≥ T₀, Real.exp (-6 * (k : ℝ) / pdQ k) ≤
        tapeProb T (fun ρ =>
          match (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
              (withTape M ρ) with
          | .sol _ => True
          | .tuple D _ => D ⊆ S0
          | .fail => False) := by
  exact ⟨pdt_sound M G U A0 k pre hpre, pdt_prob M G U A0 k pre hpre⟩

end Proved

end SubexpDeletion
