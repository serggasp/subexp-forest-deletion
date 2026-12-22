module

public import SubexpDeletionChecked

@[expose] public section

/-!
# The compared theorems, proved

The theorems that `ChallengePD.lean`, `ChallengeAFD.lean` and
`ChallengeFVSPVC.lean` state, with the same statement text, derived from the
proved results of the development (namespace `SubexpDeletion.Proved`). The
statements are the paper's, with each `match` on the algorithm's output
written as implications.
-/

namespace SubexpDeletion.Main

open Finset Algolean.Algorithms Cslib

/-- `thm:pd` (Pseudoforest Deletion). Fix any query model `M` that satisfies the
cited results (`CoreAdmissible`: the Ring CSP counting algorithm and the
sparsification theorem at their cited costs, and a polynomial `step`). There
is a constant `C` such that for every multigraph `G` and every `k`, the
randomized algorithm `pd`
* never outputs a wrong answer: on every random tape, an output `some S` is a
  set of at most `k` vertices whose deletion leaves a pseudoforest;
* succeeds with probability at least `2/3` on a YES instance (for all long
  enough tapes);
* runs in time at most `2^{C k / s(k)^{1/19}} (|G| + 2)^C` on every tape,
  where `s(k) = √(log₂(k + 2))`, that is, `2^{O(k / (log k)^{1/38})} |G|^{O(1)}`. -/
theorem pd_correct_and_time (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (∀ (T : ℕ) (ρ : Tape T) (S : Finset (Fin G.n)),
        (pd G k).eval (withTape M ρ) = some S → S.card ≤ k ∧ G.toM.InPi 1 (univ \ S)) ∧
      ((∃ S : Finset (Fin G.n), S.card ≤ k ∧ G.toM.InPi 1 (univ \ S)) →
        ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
          tapeProb T (fun ρ => (pd G k).eval (withTape M ρ) ≠ none)) ∧
      (∀ (T : ℕ) (ρ : Tape T),
        (((pd G k).time (withTape M ρ) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C) := by
  obtain ⟨C, h⟩ := Proved.pd_correct_and_time M hM
  refine ⟨C, fun G k => ⟨fun T ρ S hS => ?_, (h G k).2.1, (h G k).2.2⟩⟩
  have := (h G k).1 T ρ
  rw [hS] at this
  exact this

/-- The hypotheses of `pd_correct_and_time` can be met: some query model
satisfies `CoreAdmissible`. For the sparsification theorem this includes a
proof that set families with the cited number and frequency exist. -/
theorem coreAdmissible_exists : ∃ M : Model DelOps ℕ, CoreAdmissible M :=
  Proved.coreAdmissible_exists

/-- `thm:afd` (Almost Forest Deletion). Fix any query model `M` that satisfies
the cited results (`AFDAdmissible`). There is a constant `C` such that for
every multigraph `G` and all `k, ℓ`, the randomized algorithm `afd`
* never outputs a wrong answer: on every random tape, an output `some S` is a
  set of at most `k` vertices whose deletion leaves a graph with at most `ℓ`
  more edges than a forest (`IsAFDSol`);
* succeeds with probability at least `2/3` on a YES instance;
* runs in time at most `2^{C κ / s(κ)^{1/19}} (|G| + 2)^C` on every tape,
  where `κ = k + ℓ` and `s(x) = √(log₂(x + 2))`.
The isolation lemma used by the algorithm is proved in the development
(`Proved.isolationLemma_holds`), so it is not a hypothesis here. -/
theorem afd_correct_and_time (M : Model DelOps ℕ) (hM : AFDAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k ℓ : ℕ),
      (∀ (T : ℕ) (ρ : Tape T) (S : Finset (Fin G.n)),
        (afd G k ℓ).eval (withTape M ρ) = some S → G.IsAFDSol k ℓ S) ∧
      ((∃ S, G.IsAFDSol k ℓ S) →
        ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
          tapeProb T (fun ρ => (afd G k ℓ).eval (withTape M ρ) ≠ none)) ∧
      (∀ (T : ℕ) (ρ : Tape T),
        (((afd G k ℓ).time (withTape M ρ) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * ((k + ℓ : ℕ) : ℝ) / sfun ((k + ℓ : ℕ) : ℝ) ^ ((1 : ℝ) / 19)) *
            ((G.size : ℝ) + 2) ^ C) := by
  obtain ⟨C, h⟩ := Proved.afd_correct_and_time M hM Proved.isolationLemma_holds
  refine ⟨C, fun G k ℓ => ⟨fun T ρ S hS => ?_, (h G k ℓ).2.1, (h G k ℓ).2.2⟩⟩
  have := (h G k ℓ).1 T ρ
  rw [hS] at this
  exact this

/-- The hypotheses of `afd_correct_and_time` can be met: some query model
satisfies `AFDAdmissible`. -/
theorem afdAdmissible_exists : ∃ M : Model DelOps ℕ, AFDAdmissible M :=
  Proved.afdAdmissible_exists

/-- `thm:fvs` (deterministic Feedback Vertex Set). Fix any query model `M` that
satisfies the cited results (`Admissible`: the kernel of Cao, Chen and Liu and
the algorithm of Wu and Wang, at their cited costs). There is a constant `C`
such that for every multigraph `G` and every `k`, the deterministic algorithm
`FVSAlg.fvs` outputs a feedback vertex set of size at most `k` if one exists
and `none` otherwise, in time at most `2^k · 2^{C · gWW k} (|G| + 2)^C`. -/
theorem fvs_correct_and_time (M : Model FVSOps ℕ) (hM : Admissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (∀ S : Finset (Fin G.n), (FVSAlg.fvs G k).eval M = some S → S.card ≤ k ∧ G.IsFVS S) ∧
      ((FVSAlg.fvs G k).eval M = none → ¬ ∃ S : Finset (Fin G.n), S.card ≤ k ∧ G.IsFVS S) ∧
      (((FVSAlg.fvs G k).time M : ℕ) : ℝ) ≤
        2 ^ k * 2 ^ (C * gWW k) * ((G.size : ℝ) + 2) ^ C := by
  obtain ⟨C, h⟩ := Proved.fvs_correct_and_time M hM
  refine ⟨C, fun G k => ⟨fun S hS => ?_, fun hN => ?_, (h G k).2⟩⟩
  · have := (h G k).1
    rw [hS] at this
    exact this
  · have := (h G k).1
    rw [hN] at this
    exact this

/-- The hypotheses of `fvs_correct_and_time` can be met. -/
theorem admissible_exists : ∃ M : Model FVSOps ℕ, Admissible M :=
  Proved.admissible_exists

/-- `thm:pvc` (3-Path Vertex Cover, decision). Fix any query model `M` that
satisfies the cited results (`PVCAdmissible`: the 5k kernel of Xiao and Kou
and the Ring CSP counting algorithm). There is a constant `C` such that for
every graph `G` and every `k`, the algorithm `pvc` decides whether `G` has a
3-path vertex cover of size at most `k`, in time `2^{C · satExp k} (|G| + 2)^C`. -/
theorem pvc_correct_and_time (M : Model PVCOps ℕ) (hM : PVCAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      ((pvc G k).eval M = true ↔ G.PVCYes k) ∧
      (((pvc G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C :=
  Proved.pvc_correct_and_time M hM

/-- `thm:pvc` with the search version: `pvcSearch` outputs a 3-path vertex
cover of size at most `k` if one exists and `none` otherwise, within the same
time bound. -/
theorem pvcSearch_correct_and_time (M : Model PVCOps ℕ) (hM : PVCAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (∀ S : Finset (Fin G.n), (pvcSearch G k).eval M = some S → S.card ≤ k ∧ G.IsP3Cover S) ∧
      ((pvcSearch G k).eval M = none → ¬ G.PVCYes k) ∧
      (((pvcSearch G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by
  obtain ⟨C, h⟩ := Proved.pvcSearch_correct_and_time M hM
  refine ⟨C, fun G k => ⟨fun S hS => ?_, fun hN => ?_, (h G k).2⟩⟩
  · have := (h G k).1
    rw [hS] at this
    exact this
  · have := (h G k).1
    rw [hN] at this
    exact this

/-- The hypotheses of `pvc_correct_and_time` can be met. -/
theorem pvcAdmissible_exists : ∃ M : Model PVCOps ℕ, PVCAdmissible M :=
  Proved.pvcAdmissible_exists

/-- `cor:rpvc` (r-Path Vertex Cover). Fix any query model `M` that satisfies the
cited result (`RPVCAdmissible`: the deterministic d-Hitting Set algorithm of
Kundu et al.). For every `r` there is a constant `C` such that the algorithm
`rpvc r` decides whether a graph `G` has an `r`-path vertex cover of size at
most `k`, in time `2^{C · hsExp k} (|G| + 2)^C`. -/
theorem rpvc_correct_and_time (M : Model RPVCOps ℕ) (hM : RPVCAdmissible M) (r : ℕ) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      ((rpvc r G k).eval M = true ↔ G.RPVCYes r k) ∧
      (((rpvc r G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * hsExp k) * ((G.size : ℝ) + 2) ^ C :=
  Proved.rpvc_correct_and_time M hM r

/-- The hypotheses of `rpvc_correct_and_time` can be met. -/
theorem rpvcAdmissible_exists : ∃ M : Model RPVCOps ℕ, RPVCAdmissible M :=
  Proved.rpvcAdmissible_exists

end SubexpDeletion.Main
