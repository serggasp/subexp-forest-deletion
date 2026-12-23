module

-- Proof of `SubexpDeletion.admissible_exists` produced by claude-opus (fallback, compile round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
-- 2026-11-30: the verbatim copy of FVS.lean's definitions (checked identical) was replaced
-- by `import SubexpDeletion.FVS`, and the proof moved to `SubexpDeletion.Proved`, so that
-- the default build can check it together with the other proofs. Proof text unchanged.
public import SubexpDeletion.FVS

@[expose] public section

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion.Proved

theorem ad_min_exists {G : Graph} {U P : Finset (Fin G.n)}
    (h : ∃ S, Disjoint S P ∧ G.IsFVSOn U S) :
    ∃ S, Disjoint S P ∧ G.IsFVSOn U S ∧
      ∀ S', Disjoint S' P → G.IsFVSOn U S' → S.card ≤ S'.card := by
  classical
  have hk : ∃ c, ∃ S, Disjoint S P ∧ G.IsFVSOn U S ∧ S.card = c := by
    obtain ⟨S, hS⟩ := h
    exact ⟨S.card, S, hS.1, hS.2, rfl⟩
  obtain ⟨S, hd, hf, hc⟩ := Nat.find_spec hk
  refine ⟨S, hd, hf, fun S' hd' hf' => ?_⟩
  rw [hc]
  exact Nat.find_min' hk ⟨S', hd', hf', rfl⟩

open Classical in
noncomputable def adWw (G : Graph) (U P : Finset (Fin G.n)) : Option (Finset (Fin G.n)) :=
  if h : ∃ S, Disjoint S P ∧ G.IsFVSOn U S then
    some (Classical.choose (ad_min_exists h))
  else none

def adTriv : KernelOut := ⟨⟨0, 0, fun i => Fin.elim0 i⟩, ∅, ∅, 0⟩

open Classical in
noncomputable def adKer (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ) : Option KernelOut :=
  if _h : ∃ S, G.IsDisjointSol U X k S then some adTriv else none

open Classical in
noncomputable def adLift (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ) (K : KernelOut)
    (S' : Finset (Fin K.G'.n)) : Finset (Fin G.n) :=
  if h : ∃ S, G.IsDisjointSol U X k S then Classical.choose h else ∅

noncomputable def adEval {ι : Type} : FVSOps ι → ι
  | .wuWang G U P => adWw G U P
  | .kernel G U X k => adKer G U X k
  | .lift G U X k K S' => adLift G U X k K S'
  | .step _ => ()

noncomputable def adModel : Model FVSOps ℕ where
  evalQuery := fun q => adEval q
  cost := fun _ => 0

theorem ad_ker_some {G : Graph} {U X : Finset (Fin G.n)} {k : ℕ} {K : KernelOut}
    (h : adKer G U X k = some K) : K = adTriv ∧ ∃ S, G.IsDisjointSol U X k S := by
  unfold adKer at h
  split_ifs at h with h1
  exact ⟨(Option.some.inj h).symm, h1⟩

theorem ad_triv_empty_sol : ∃ S', adTriv.G'.IsDisjointSol adTriv.U' adTriv.X' adTriv.k' S' := by
  refine ⟨∅, Finset.disjoint_empty_left _, ?_, Finset.empty_subset _, ?_⟩
  · rw [Finset.card_empty]
    exact Nat.zero_le _
  · intro v _
    exact Fin.elim0 v

/-- The specifications can be met, so the main theorem is not vacuous. -/
theorem admissible_exists : ∃ M : Model FVSOps ℕ, Admissible M := by
  refine ⟨adModel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ww_correct
    intro G U P _ _
    have key : adModel.evalQuery (FVSOps.wuWang G U P) = adWw G U P := rfl
    rw [key]
    by_cases h : ∃ S, Disjoint S P ∧ G.IsFVSOn U S
    · have hw : adWw G U P = some (Classical.choose (ad_min_exists h)) := by
        unfold adWw
        rw [dif_pos h]
      rw [hw]
      exact Classical.choose_spec (ad_min_exists h)
    · have hw : adWw G U P = none := by
        unfold adWw
        rw [dif_neg h]
      rw [hw]
      exact h
  · -- ww_cost
    refine ⟨0, ?_⟩
    intro G U P _ _
    simp [adModel]
  · -- ccl_no
    intro G U X k _ hnone hex
    have h1 : adKer G U X k = some adTriv := by
      unfold adKer
      rw [dif_pos hex]
    have h2 : adModel.evalQuery (FVSOps.kernel G U X k) = some adTriv := h1
    rw [h2] at hnone
    cases hnone
  · -- ccl_correct
    intro G U X k _ K hK
    have h1 : adKer G U X k = some K := hK
    obtain ⟨hK0, hex⟩ := ad_ker_some h1
    subst hK0
    refine ⟨by simp [adTriv], ?_, Finset.empty_subset _, by simp [adTriv], ?_, ?_⟩
    · unfold Graph.SimpleOn
      exact ⟨fun e _ => Fin.elim0 e, fun e _ => Fin.elim0 e⟩
    · exact ⟨fun _ => ad_triv_empty_sol, fun _ => hex⟩
    · intro S' _
      have hl : adModel.evalQuery (FVSOps.lift G U X k adTriv S') = adLift G U X k adTriv S' :=
        rfl
      rw [hl]
      unfold adLift
      rw [dif_pos hex]
      exact Classical.choose_spec hex
  · -- ccl_cost
    refine ⟨0, ?_⟩
    intro G U X k _
    refine ⟨by simp [adModel], ?_⟩
    intro K hK
    have h1 : adKer G U X k = some K := hK
    obtain ⟨hK0, _⟩ := ad_ker_some h1
    subst hK0
    refine ⟨by simp [adTriv, Graph.size], ?_⟩
    intro S'
    simp [adModel]
  · -- step_cost
    refine ⟨0, ?_⟩
    intro G
    simp [adModel]

end SubexpDeletion.Proved

#print axioms SubexpDeletion.Proved.admissible_exists
