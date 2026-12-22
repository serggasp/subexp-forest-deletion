module

public import SubexpDeletion.Proofs.PdAlgHelpers

@[expose] public section

/-!
# `thm:pd`: the compression step and the main theorem

The targets `pd_compress_spec` and `pd_correct_and_time` of
`SubexpDeletion/PD.lean` are restated as `SubexpDeletion.Proved.*` and proved
from the helpers below, the general facts of
`SubexpDeletion/Proofs/PdAlgHelpers.lean`, and the proved results
`Proved.pd_trial` (`prop:pd-trial`), `Proved.itercomp_random`
(`lem:itercomp`), `ShortState.Proved.*` (`lem:shortening`),
`MGraph.Proved.*` (`lem:family`), `Proved.pdCNF_*` (`lem:pd-cnf`) and
`amplification`.

## Plan

One trial `pdOneTrial G U A₀ k [r, t]` runs the structural trial; a solution
`D` is returned, a tuple `(D, B)` gives the shortened state
`t = pdaT G U D B`, the family `pdaF`, `h = pdaH k D B`, `j = pdaJ k`, the
sparsifier's output `pdaFams` and the kept families `pdaKept`; each kept `F'`
is one branch `pdaBr` (the graph `G'` renumbered, `Q'` renumbered, the padded
formula `pdaPsi`, decided, self-reduced and verified).

* Soundness: only verified sets are returned (`pda_pdBranch_sound`), and a
  returned `D` is a solution by `pd_trial`.
* Completeness of one trial: a tuple with `D ⊆ S₀` gives `Ŝ` in the shortened
  graph (`pda_project`), `X_Ŝ` hits a kept family (`pda_exists_kept`), whose
  formula is satisfiable (`pda_branch_local_good`, `pda_psi_sat_of`); every
  satisfying assignment lifts to a solution (`pda_branch_lift`), so the
  branch answers (`pda_pdBranch_some`).
* Probability: trial `t` reads only `addr (r :: t :: _)`
  (`pda_oneTrial_local`), so the failures of distinct trials are independent
  (`pda_indep_split`), and `amplification` gives `1 - 1/(3n)`.
* Time: with `x = k / s(k)^{1/19}` and `P = |I| + 2`, every piece is at most
  `pdaBnd C G k = 2^{C x} P^C` (`pda_struct_bnd`, `pda_sparsify_bnd`,
  `pda_kept_len_bnd`, `pda_br_bnd`, `pda_trials_bnd`), using
  `k/q ≤ 2x` and `k q^18 / s(k) ≤ 32^19 x` (`pda_kq_le`, `pda_kq26_le`).
-/

open Finset Algolean.Algorithms Cslib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-! ## Names for the parts of one trial -/

/-- The shortened state `Ĥ` of `H = G[U \ D]` with respect to `B`. -/
noncomputable def pdaT (G : Graph) (U D B : Finset (Fin G.n)) : ShortState (Fin G.n) (Fin G.m) :=
  shortenOf B (ShortState.ofSet G.toM (U \ D))

/-- The family `F(Ĥ, B)`. -/
noncomputable def pdaF (G : Graph) (U D B : Finset (Fin G.n)) :
    Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})) :=
  (pdaT G U D B).toM.family (pdaT G U D B).verts B

/-- `h = ℓ + |B|` with `ℓ = k - |D|`. -/
def pdaH {n : ℕ} (k : ℕ) (D B : Finset (Fin n)) : ℕ := k - D.card + B.card

/-- `j = 2 log₂ q` (so `ε = 2^{-j} = q^{-2}`). -/
noncomputable def pdaJ (k : ℕ) : ℕ := 2 * Nat.log 2 (pdQ k)

/-- The sparsifier's output families. -/
noncomputable def pdaFams (M : Model DelOps ℕ) (G : Graph) (U : Finset (Fin G.n)) (k : ℕ)
    (D B : Finset (Fin G.n)) :
    List (Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :=
  M.evalQuery (DelOps.sparsify (pdaF G U D B) (pdaH k D B) (pdaJ k))

/-- The kept families (at most `Δ h` sets). -/
noncomputable def pdaKept (M : Model DelOps ℕ) (G : Graph) (U : Finset (Fin G.n)) (k : ℕ)
    (D B : Finset (Fin G.n)) :
    List (Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :=
  (pdaFams M G U k D B).filter (fun F' => F'.card ≤ 6 ^ 8 * pdQ k ^ 16 * pdaH k D B)

/-- `V(G')` for the family `F'`. -/
noncomputable def pdaXV (G : Graph) (U D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :
    Finset (Fin G.n) :=
  (pdaT G U D B).toM.vertsG' (pdaT G U D B).verts B F'

/-- `G'` renumbered, the graph `J` of the branch for `F'`. -/
noncomputable def pdaJG (G : Graph) (U D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) : Graph :=
  ((pdaT G U D B).toM.G' (pdaT G U D B).verts B F').toGraph (pdaXV G U D B F')

/-- `Q'` renumbered. -/
noncomputable def pdaQs (G : Graph) (U D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :
    List (Finset (Fin (pdaJG G U D B F').n)) :=
  (MGraph.Qp B F').toList.map (toLocal (pdaXV G U D B F'))

/-- The branch for the family `F'`. -/
noncomputable def pdaBr (G : Graph) (U : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) :=
  pdBranchOf G U D k (k - D.card) (pdNStar k (pdQ k))
    ((pdaT G U D B).toM.G' (pdaT G U D B).verts B F')
    ((pdaT G U D B).toM.vertsG' (pdaT G U D B).verts B F') (MGraph.Qp B F')

/-- The number of variables of a padded branch, `max(n*, n + 3m)`. -/
noncomputable def pdaNN (J : Graph) (Qs : List (Finset (Fin J.n))) (ℓ Nst : ℕ) : ℕ :=
  max Nst (pdVars J)

/-- The padded constraints of a branch. -/
noncomputable def pdaPsi (J : Graph) (Qs : List (Finset (Fin J.n))) (ℓ Nst : ℕ) : Constraints :=
  (pdGamma J Qs).pad (pdVars J) (pdaNN J Qs ℓ Nst - pdVars J)

/-- The literals returned by the self-reduction of a branch for size `j`. -/
noncomputable def pdaUs (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (J : Graph)
    (Qs : List (Finset (Fin J.n))) (ℓ Nst j : ℕ) : List Lit :=
  (countReduce (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst) (dForm J.n) (fun f' => decide (0 < f' [j]))
    ((List.finRange J.n).map J.dLit)).eval (withTape M ρ)

open Classical in
/-- The candidate solution of a branch from the returned literals. -/
noncomputable def pdaSol {n : ℕ} {J : Graph} (back : Finset (Fin J.n) → Finset (Fin n))
    (D : Finset (Fin n)) (us : List Lit) : Finset (Fin n) :=
  back ((univ : Finset (Fin J.n)).filter (fun v => J.dLit v ∈ us)) ∪ D

/-- What `prop:pd-trial` guarantees for a returned tuple `(D, B)`. -/
def pdaTupleOK (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n)) : Prop :=
  D ⊆ A0 ∧ D.card < k ∧ B ⊆ U \ D ∧ B.card ≤ 7 * k * pdQ k ∧
    PiPD G ((U \ D) \ B) ∧
    ∀ w ∈ (U \ D) \ B,
      (G.toM.edgesBetween (G.toM.compVerts ((U \ D) \ B) w) B).card ≤ 2 * pdQ k + 2

/-- `x = k / s(k)^{1/19}`. -/
noncomputable def pdaX (k : ℕ) : ℝ := (k : ℝ) / sfun k ^ ((1 : ℝ) / 19)

/-- The bound shape `2^{C x} (|I| + 2)^C`. -/
noncomputable def pdaBnd (C : ℕ) (G : Graph) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((C : ℝ) * pdaX k) * ((G.size : ℝ) + 2) ^ C

/-! ## Unfolding -/

/-- One trial, evaluated. -/
theorem pda_oneTrial_eval (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ) :
    (pdOneTrial G U A0 k pre).eval (withTape M ρ) =
      match (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
          (withTape M ρ) with
      | .fail => none
      | .sol D => some D
      | .tuple D B => (firstSome (pdaKept M G U k D B) (pdaBr G U k D B)).eval (withTape M ρ) := by
  unfold pdOneTrial
  simp only [Prog.eval_bind]
  cases (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval (withTape M ρ) <;>
    rfl

/-- One trial, cost. -/
theorem pda_oneTrial_time (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ) :
    (pdOneTrial G U A0 k pre).time (withTape M ρ) =
      (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).time (withTape M ρ) +
      match (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
          (withTape M ρ) with
      | .fail => 0
      | .sol _ => 0
      | .tuple D B => M.cost (DelOps.step G) +
          (M.cost (DelOps.sparsify (pdaF G U D B) (pdaH k D B) (pdaJ k)) +
          (firstSome (pdaKept M G U k D B) (pdaBr G U k D B)).time (withTape M ρ)) := by
  unfold pdOneTrial
  simp only [Prog.time_bind]
  cases (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval (withTape M ρ) <;>
    simp [Prog.time_bind]
  rfl

open Classical in
/-- A branch, evaluated: count, take the least `j ≤ ℓ` with `N_j > 0`,
self-reduce and verify. -/
theorem pda_pdBranch_eval (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) :
    (pdBranch G U D k ℓ Nst J Qs back).eval (withTape M ρ) =
      match (List.range (ℓ + 1)).find? (fun j => decide (0 <
          M.evalQuery (DelOps.count (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst) (dForm J.n)) [j])) with
      | none => none
      | some j =>
        if pdaSol back D (pdaUs M ρ J Qs ℓ Nst j) ⊆ U ∧ (pdaSol back D (pdaUs M ρ J Qs ℓ Nst j)).card ≤ k ∧
            PiPD G (U \ pdaSol back D (pdaUs M ρ J Qs ℓ Nst j))
        then some (pdaSol back D (pdaUs M ρ J Qs ℓ Nst j)) else none := by
  unfold pdBranch pdaSol pdaUs pdaPsi pdaNN
  simp only [Prog.eval_bind]
  rw [show (detQ (DelOps.count (max Nst (pdVars J))
          ((pdGamma J Qs).pad (pdVars J) (max Nst (pdVars J) - pdVars J)) (dForm J.n)) :
          Prog (WithCoins DelOps) _).eval (withTape M ρ) =
      M.evalQuery (DelOps.count (max Nst (pdVars J))
          ((pdGamma J Qs).pad (pdVars J) (max Nst (pdVars J) - pdVars J)) (dForm J.n)) from rfl]
  rcases (List.range (ℓ + 1)).find? (fun j => decide (0 <
      M.evalQuery (DelOps.count (max Nst (pdVars J))
          ((pdGamma J Qs).pad (pdVars J) (max Nst (pdVars J) - pdVars J)) (dForm J.n)) [j])) with
    _ | j
  · rfl
  · simp only [Prog.eval_bind]
    split_ifs <;> rfl

/-- A branch, cost: two `step`s, one `count` query and the self-reduction. -/
theorem pda_pdBranch_time (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) :
    (pdBranch G U D k ℓ Nst J Qs back).time (withTape M ρ) ≤
      2 * M.cost (DelOps.step G) +
        M.cost (DelOps.count (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst) (dForm J.n)) +
        ∑ j ∈ Finset.range (ℓ + 1),
          (countReduce (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst) (dForm J.n)
            (fun f' => decide (0 < f' [j])) ((List.finRange J.n).map J.dLit)).time
              (withTape M ρ) := by
  have hcost : ∀ {ι : Type} (q : DelOps ι),
      (withTape M ρ).cost (WithCoins.det q) = M.cost q := fun _ => rfl
  have hev : ∀ {ι : Type} (q : DelOps ι),
      (withTape M ρ).evalQuery (WithCoins.det q) = M.evalQuery q := fun _ => rfl
  unfold pdBranch pdaPsi pdaNN
  simp only [Prog.time_bind, Prog.time_lift, Prog.eval_lift, Prog.time_pure, hcost, hev]
  rcases hf : (List.range (ℓ + 1)).find? (fun j => decide (0 <
      M.evalQuery (DelOps.count (max Nst (pdVars J))
        ((pdGamma J Qs).pad (pdVars J) (max Nst (pdVars J) - pdVars J)) (dForm J.n)) [j])) with
    _ | j
  · simp only [Prog.time_pure]
    omega
  · have hj : j ∈ Finset.range (ℓ + 1) := by
      have := List.mem_of_find?_eq_some hf
      simpa using this
    simp only [Prog.time_bind, Prog.time_lift, hcost]
    have hle := Finset.single_le_sum (f := fun j => (countReduce (pdaNN J Qs ℓ Nst)
      (pdaPsi J Qs ℓ Nst) (dForm J.n) (fun f' => decide (0 < f' [j]))
        ((List.finRange J.n).map J.dLit)).time (withTape M ρ)) (fun _ _ => Nat.zero_le _) hj
    simp only [pdaNN, pdaPsi] at hle
    split_ifs <;> simp only [Prog.time_pure] <;> omega

/-- The compression step is `firstSome` over the trials. -/
theorem pda_compress_eq (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ) :
    pdCompress G U A0 k r =
      firstSome (List.range (pdTrials G.n k)) (fun t => pdOneTrial G U A0 k [r, t]) := rfl

/-- A branch of a trial is a `pdBranch`. -/
theorem pda_br_eq (G : Graph) (U : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :
    pdaBr G U k D B F' = pdBranch G U D k (k - D.card) (pdNStar k (pdQ k))
      (pdaJG G U D B F') (pdaQs G U D B F') (fromLocal (pdaXV G U D B F')) := rfl

/-! ## A branch: soundness, tape independence, success, cost -/

/-- A branch returns only verified solutions. -/
theorem pda_pdBranch_sound (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (S : Finset (Fin G.n))
    (h : (pdBranch G U D k ℓ Nst J Qs back).eval (withTape M ρ) = some S) :
    S ⊆ U ∧ S.card ≤ k ∧ PiPD G (U \ S) := by
  rw [pda_pdBranch_eval] at h
  split at h
  · exact absurd h (by simp)
  · split_ifs at h with h2
    simp only [Option.some.injEq] at h
    subst h
    exact h2

/-- A branch does not read the tape. -/
theorem pda_pdBranch_tape (M : Model DelOps ℕ) {T : ℕ} (ρ ρ' : Tape T) (G : Graph)
    (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) :
    (pdBranch G U D k ℓ Nst J Qs back).eval (withTape M ρ) =
      (pdBranch G U D k ℓ Nst J Qs back).eval (withTape M ρ') := by
  rw [pda_pdBranch_eval, pda_pdBranch_eval]
  have : pdaUs M ρ J Qs ℓ Nst = pdaUs M ρ' J Qs ℓ Nst := funext fun j => by
    unfold pdaUs
    exact cr_tape M ρ _ _ _ ρ' _ _
  rw [this]

/-- The padded constraints are on the variables `< N`, `J.n ≤ N`, `Nst ≤ N`,
and have at most `8(n + m) + 2|Qs| + N` literal occurrences. -/
theorem pda_psi_wf (J : Graph) (Qs : List (Finset (Fin J.n))) (ℓ Nst : ℕ)
    (hQ : ∀ q ∈ Qs, q.card ≤ 2) :
    (pdaPsi J Qs ℓ Nst).VarsLt (pdaNN J Qs ℓ Nst) ∧
      J.n ≤ pdaNN J Qs ℓ Nst ∧ Nst ≤ pdaNN J Qs ℓ Nst ∧ pdVars J ≤ pdaNN J Qs ℓ Nst ∧
      (pdaPsi J Qs ℓ Nst).occ ≤ 8 * (J.n + J.m) + 2 * Qs.length + pdaNN J Qs ℓ Nst := by
  obtain ⟨hV, -, hO⟩ := Proved.pdGamma_size J Qs hQ
  have hNi : pdVars J ≤ pdaNN J Qs ℓ Nst := le_max_right _ _
  have hNs : Nst ≤ pdaNN J Qs ℓ Nst := le_max_left _ _
  have hw := cons_pad_wf (d := pdaNN J Qs ℓ Nst - pdVars J) hV
  have hV' : (pdaPsi J Qs ℓ Nst).VarsLt (pdaNN J Qs ℓ Nst) := by
    have h := hw.1
    rwa [show pdVars J + (pdaNN J Qs ℓ Nst - pdVars J) = pdaNN J Qs ℓ Nst by omega] at h
  have hO' : (pdaPsi J Qs ℓ Nst).occ = (pdGamma J Qs).occ + (pdaNN J Qs ℓ Nst - pdVars J) :=
    hw.2
  have hJ : J.n ≤ pdVars J := by unfold pdVars; omega
  refine ⟨hV', by omega, hNs, hNi, ?_⟩
  rw [hO']
  omega

/-- The padded constraints have at most `2m + |Qs| + n + N` constraints. -/
theorem pda_psi_len (J : Graph) (Qs : List (Finset (Fin J.n))) (ℓ Nst : ℕ) :
    (pdaPsi J Qs ℓ Nst).cls.length + (pdaPsi J Qs ℓ Nst).amo.length ≤
      2 * J.m + Qs.length + J.n + pdaNN J Qs ℓ Nst := by
  unfold pdaPsi
  rw [cons_len_pad]
  have h1 : (pdEdgeCl J).length ≤ 2 * J.m := by
    unfold pdEdgeCl
    rw [List.length_flatMap]
    calc _ ≤ ((List.finRange J.m).map (fun _ => 2)).sum := by
          apply List.sum_le_sum
          intro e _
          unfold pdEdgeClauses
          dsimp only
          split_ifs <;> simp
      _ = 2 * J.m := by simp [List.sum_replicate, List.map_const', mul_comm]
  have h2 : (pdGamma J Qs).cls.length + (pdGamma J Qs).amo.length ≤ 2 * J.m + Qs.length + J.n := by
    rw [pdGamma_eq]
    simp only [List.length_append, pdQCl, pdLists, List.length_map, List.length_finRange]
    omega
  omega

open Classical in
/-- A local solution of size `j` makes `N_j` of the padded constraints
positive. -/
theorem pda_psi_pos_of (J : Graph) (Qs : List (Finset (Fin J.n))) (ℓ Nst : ℕ)
    (hQ : ∀ q ∈ Qs, q.card ≤ 2) (S : Finset (Fin J.n))
    (hSQ : ∀ q ∈ Qs, ∃ v ∈ q, v ∈ S) (hpi : J.toM.InPi 1 (univ \ S)) :
    0 < numV (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst) (dForm J.n) [S.card] := by
  obtain ⟨β, hβ, hsat⟩ := (Proved.pdGamma_correct J Qs S).2 ⟨hSQ, hpi⟩
  obtain ⟨hV, -, -⟩ := Proved.pdGamma_size J Qs hQ
  obtain ⟨-, hJn, -, hNi, -⟩ := pda_psi_wf J Qs ℓ Nst hQ
  set NN := pdaNN J Qs ℓ Nst
  let α : Fin NN → Bool := fun i => if i.val < pdVars J then β i.val else false
  have hext : ∀ x < pdVars J, CNF.extend α x = β x := by
    intro x hx
    simp [α, CNF.extend, hx, show x < NN by omega]
  unfold numV
  refine Finset.card_pos.2 ⟨α, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · unfold pdaPsi Constraints.pad
    rw [cons_sat_addUnits]
    refine ⟨(cons_sat_congr hext hV).2 hsat, fun l hl => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
    simp only [Lit.eval, Bool.false_eq_true, ite_false, Bool.not_eq_true']
    simp [α, CNF.extend]
  · simp only [dForm, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [pda_linVal_dForm hJn]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hext v.val (by have := v.isLt; unfold pdVars; omega), hβ v]
    simp

open Classical in
/-- A satisfying assignment of the padded constraints gives a local solution
`{v : d_v = 1}`, of size `Σ_v d_v`. -/
theorem pda_psi_recover (J : Graph) (Qs : List (Finset (Fin J.n))) (ℓ Nst : ℕ)
    (hQ : ∀ q ∈ Qs, q.card ≤ 2) (β : ℕ → Bool) (h : (pdaPsi J Qs ℓ Nst).Sat β) :
    (∀ q ∈ Qs, ∃ v ∈ q, v ∈ (univ : Finset (Fin J.n)).filter (fun v => β v.val = true)) ∧
      J.toM.InPi 1 (univ \ (univ : Finset (Fin J.n)).filter (fun v => β v.val = true)) := by
  unfold pdaPsi Constraints.pad at h
  rw [cons_sat_addUnits] at h
  have hmem : ∀ v : Fin J.n,
      β v.val = decide (v ∈ (univ : Finset (Fin J.n)).filter (fun v => β v.val = true)) := by
    intro v
    simp
  exact (Proved.pdGamma_correct J Qs _).1 ⟨β, hmem, h.1⟩

/-- A `Forall₂` relation gives a partner for every element on the left. -/
theorem pda_forall₂_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {x : α}, x ∈ l₁ → ∃ u ∈ l₂, R x u
  | _, _, .nil, _, hx => by simp at hx
  | _, _, .cons hab hrest, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨u, hu, h⟩ := pda_forall₂_mem hrest hx
      exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

/-- `N_j > 0` survives splitting. -/
theorem pda_good_split (N : ℕ) (n j : ℕ) :
    ∀ (Γ : Constraints) (x : Lit), Γ.VarsLt N → x.var < N →
      decide (0 < numV N Γ (dForm n) [j]) = true →
      decide (0 < numV N (Γ.addUnits [x]) (dForm n) [j]) = true ∨
        decide (0 < numV N (Γ.addUnits [x.neg]) (dForm n) [j]) = true := by
  intro Γ x _ hx h
  simp only [decide_eq_true_eq] at h ⊢
  rw [numV_split1 N Γ (dForm n) [j] x hx] at h
  omega

open Classical in
/-- A branch with a local solution of size at most `ℓ`, whose every local
solution lifts to a solution of `G[U]`, answers. -/
theorem pda_pdBranch_some (M : Model DelOps ℕ) (hM : CoreAdmissible M) {T : ℕ} (ρ : Tape T)
    (G : Graph) (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (hQ : ∀ q ∈ Qs, q.card ≤ 2)
    (S0 : Finset (Fin J.n)) (hS0 : S0.card ≤ ℓ) (hS0Q : ∀ q ∈ Qs, ∃ v ∈ q, v ∈ S0)
    (hS0pi : J.toM.InPi 1 (univ \ S0))
    (hgood : ∀ S : Finset (Fin J.n), S.card ≤ ℓ → (∀ q ∈ Qs, ∃ v ∈ q, v ∈ S) →
      J.toM.InPi 1 (univ \ S) →
      back S ∪ D ⊆ U ∧ (back S ∪ D).card ≤ k ∧ PiPD G (U \ (back S ∪ D))) :
    (pdBranch G U D k ℓ Nst J Qs back).eval (withTape M ρ) ≠ none := by
  obtain ⟨hV, hJn, -, -, -⟩ := pda_psi_wf J Qs ℓ Nst hQ
  set NN := pdaNN J Qs ℓ Nst with hNN
  have hcorr := fun Γ hΓ => hM.count_correct NN Γ (dForm J.n) hΓ
  have hpos := pda_psi_pos_of J Qs ℓ Nst hQ S0 hS0Q hS0pi
  rw [pda_pdBranch_eval, hcorr _ hV]
  have hex : ∃ j ∈ List.range (ℓ + 1),
      decide (0 < numV NN (pdaPsi J Qs ℓ Nst) (dForm J.n) [j]) = true :=
    ⟨S0.card, List.mem_range.2 (by omega), by simpa using hpos⟩
  rcases hfind : (List.range (ℓ + 1)).find?
      (fun j => decide (0 < numV NN (pdaPsi J Qs ℓ Nst) (dForm J.n) [j])) with _ | j
  · exfalso
    obtain ⟨j, hj, hjt⟩ := hex
    exact absurd hjt (by simpa using List.find?_eq_none.1 hfind j hj)
  · have hjt := List.find?_some hfind
    have hjr : j ≤ ℓ := by
      have := List.mem_of_find?_eq_some hfind
      simp at this; omega
    have hdl : ∀ x ∈ (List.finRange J.n).map J.dLit, x.var < NN :=
      fun x hx => lt_of_lt_of_le (pdDLits_vars J x hx) hJn
    obtain ⟨hF2, hfin⟩ := cr_spec M ρ NN (dForm J.n) (fun f' => decide (0 < f' [j])) hcorr
      (pda_good_split NN J.n j) ((List.finRange J.n).map J.dLit) (pdaPsi J Qs ℓ Nst) hV hdl hjt
    simp only [decide_eq_true_eq] at hfin
    obtain ⟨α, hα⟩ := Finset.card_pos.1 hfin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    obtain ⟨hsat, hval⟩ := hα
    rw [cons_sat_addUnits] at hsat
    set us := (countReduce NN (pdaPsi J Qs ℓ Nst) (dForm J.n) (fun f' => decide (0 < f' [j]))
      ((List.finRange J.n).map J.dLit)).eval (withTape M ρ) with hus
    have hall : ∀ v : Fin J.n, J.dLit v ∈ us ∨ (J.dLit v).neg ∈ us := by
      intro v
      have hm : J.dLit v ∈ (List.finRange J.n).map J.dLit :=
        List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩
      obtain ⟨u, hu, hxu⟩ := pda_forall₂_mem hF2 hm
      rcases hxu with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hu
    have hset := pda_dLit_filter J us (CNF.extend α) hsat.2 hall
    have hrec := pda_psi_recover J Qs ℓ Nst hQ (CNF.extend α) hsat.1
    have hcard : ((univ : Finset (Fin J.n)).filter (fun v => CNF.extend α v.val = true)).card
        ≤ ℓ := by
      simp only [dForm, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hval
      rw [pda_linVal_dForm hJn] at hval
      omega
    have hsol : pdaSol back D (pdaUs M ρ J Qs ℓ Nst j) =
        back ((univ : Finset (Fin J.n)).filter (fun v => CNF.extend α v.val = true)) ∪ D := by
      unfold pdaSol pdaUs
      rw [← hNN, ← hus, hset]
    simp only
    rw [hsol, if_pos (hgood _ hcard hrec.1 hrec.2)]
    exact Option.some_ne_none _

/-- The cost of a branch: two `step`s and at most `J.n + 1` `count` queries
per `j ≤ ℓ`, each on the padded constraints with at most `J.n` unit clauses
added. -/
theorem pda_pdBranch_time_le (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U D : Finset (Fin G.n)) (k ℓ Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (hQ : ∀ q ∈ Qs, q.card ≤ 2)
    (Bst Bs : ℝ) (hBs : 0 ≤ Bs) (hst : (M.cost (DelOps.step G) : ℝ) ≤ Bst)
    (hcost : ∀ Γ' : Constraints, Γ'.VarsLt (pdaNN J Qs ℓ Nst) →
      Γ'.occ ≤ (pdaPsi J Qs ℓ Nst).occ + J.n →
      Γ'.cls.length + Γ'.amo.length ≤
        (pdaPsi J Qs ℓ Nst).cls.length + (pdaPsi J Qs ℓ Nst).amo.length + J.n →
      (M.cost (DelOps.count (pdaNN J Qs ℓ Nst) Γ' (dForm J.n)) : ℝ) ≤ Bs) :
    (((pdBranch G U D k ℓ Nst J Qs back).time (withTape M ρ) : ℕ) : ℝ) ≤
      2 * Bst + ((ℓ + 1) * J.n + 1 : ℝ) * Bs := by
  obtain ⟨hV, hJn, -, -, -⟩ := pda_psi_wf J Qs ℓ Nst hQ
  have hxs := pdDLits_length J
  have hvars : ∀ x ∈ (List.finRange J.n).map J.dLit, x.var < pdaNN J Qs ℓ Nst :=
    fun x hx => lt_of_lt_of_le (pdDLits_vars J x hx) hJn
  have hcost0 : (M.cost (DelOps.count (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst) (dForm J.n)) : ℝ)
      ≤ Bs := hcost _ hV (by omega) (by omega)
  have hsr : ∀ j, (((countReduce (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst) (dForm J.n)
      (fun f' => decide (0 < f' [j])) ((List.finRange J.n).map J.dLit)).time
        (withTape M ρ) : ℕ) : ℝ) ≤ (J.n : ℝ) * Bs := by
    intro j
    have := cr_time M ρ _ (dForm J.n) (fun f' => decide (0 < f' [j])) Bs hBs _ _ hV hvars
      (fun Γ' h1 h2 h3 => hcost Γ' h1 (by rw [hxs] at h2; exact h2) (by rw [hxs] at h3; exact h3))
    rwa [hxs] at this
  have hct := (Nat.cast_le (α := ℝ)).mpr (pda_pdBranch_time M ρ G U D k ℓ Nst J Qs back)
  push_cast at hct
  have hsum : (∑ j ∈ Finset.range (ℓ + 1), (((countReduce (pdaNN J Qs ℓ Nst) (pdaPsi J Qs ℓ Nst)
      (dForm J.n) (fun f' => decide (0 < f' [j])) ((List.finRange J.n).map J.dLit)).time
        (withTape M ρ) : ℕ) : ℝ)) ≤ ((ℓ : ℝ) + 1) * ((J.n : ℝ) * Bs) := by
    calc _ ≤ ∑ _j ∈ Finset.range (ℓ + 1), (J.n : ℝ) * Bs := Finset.sum_le_sum (fun j _ => hsr j)
      _ = _ := by simp
  nlinarith

/-! ## The shortened state of a tuple -/

/-- `shortenOf` applies the rules exhaustively.
Proof: `unfold shortenOf`; `Classical.epsilon_spec` with
`ShortState.Proved.exists_reduced B s`. -/
theorem pda_shortenOf_spec {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (B : Finset V) (s : ShortState V E) :
    Relation.ReflTransGen (ShortState.ShortStep B) s (shortenOf B s) ∧
      ShortState.Reduced B (shortenOf B s) := by
  unfold shortenOf
  exact Classical.epsilon_spec (ShortState.Proved.exists_reduced B s)

-- proof of `pda_rtg_props` by claude-haiku (fallback, compile round 1)
/-- Shortening keeps well-formedness, `B` and only removes vertices.
Proof: `Relation.ReflTransGen.head_induction_on` (or `induction` on the
closure) with `ShortState.Proved.ShortStep.wf`, `.subset`, `.verts_subset`. -/
theorem pda_rtg_props {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (B : Finset V) {s t : ShortState V E}
    (h : Relation.ReflTransGen (ShortState.ShortStep B) s t) (hwf : s.WF) (hB : B ⊆ s.verts) :
    t.WF ∧ B ⊆ t.verts ∧ t.verts ⊆ s.verts := by
  induction h with
  | refl => exact ⟨hwf, hB, Finset.Subset.refl _⟩
  | tail _ hst ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨ShortState.Proved.ShortStep.wf hst h1, ShortState.Proved.ShortStep.subset hst h2, fun x hx => h3 (ShortState.Proved.ShortStep.verts_subset hst hx)⟩

-- proof of `pda_t_props` by claude-haiku (fallback, compile round 1)
/-- The facts about `t = pdaT G U D B` for a tuple from the trial.
Proof: `pda_shortenOf_spec`, `pda_rtg_props` with
`ShortState.Proved.ofSet_wf`; `(ofSet G.toM (U \ D)).verts = U \ D` (`rfl`);
`B ⊆ U \ D` from `hok`; `H - B ∈ Π_1` for the initial state by
`ShortState.Proved.ofSet_inPi` (`(U \ D) \ B ⊆ U \ D`) and `hok` (`PiPD`);
then `ShortState.Proved.shortening_pi`. -/
theorem pda_t_props (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) :
    (pdaT G U D B).WF ∧ ShortState.Reduced B (pdaT G U D B) ∧ B ⊆ (pdaT G U D B).verts ∧
      (pdaT G U D B).verts ⊆ U \ D ∧
      (pdaT G U D B).toM.InPi 1 ((pdaT G U D B).verts \ B) ∧
      Relation.ReflTransGen (ShortState.ShortStep B) (ShortState.ofSet G.toM (U \ D))
        (pdaT G U D B) ∧
      (ShortState.ofSet G.toM (U \ D)).toM.InPi 1 ((ShortState.ofSet G.toM (U \ D)).verts \ B) := by
  unfold pdaTupleOK at hok
  unfold pdaT
  obtain ⟨-, -, hBUD, -, hpi, -⟩ := hok
  obtain ⟨hrtg, hred⟩ := pda_shortenOf_spec B (ShortState.ofSet G.toM (U \ D))
  have hwf0 : (ShortState.ofSet G.toM (U \ D)).WF := ShortState.Proved.ofSet_wf G.toM (U \ D)
  have hv0 : (ShortState.ofSet G.toM (U \ D)).verts = U \ D := rfl
  have hB0 : B ⊆ (ShortState.ofSet G.toM (U \ D)).verts := by rw [hv0]; exact hBUD
  have hpi0 : (ShortState.ofSet G.toM (U \ D)).toM.InPi 1
      ((ShortState.ofSet G.toM (U \ D)).verts \ B) := by
    rw [hv0]
    exact (ShortState.Proved.ofSet_inPi G.toM (U \ D) 1 Finset.sdiff_subset).mpr hpi
  obtain ⟨hwfT, hBT, hsub⟩ := pda_rtg_props B hrtg hwf0 hB0
  refine ⟨hwfT, hred, hBT, fun x hx => ?_, ShortState.Proved.shortening_pi 1 B hwf0 hB0 hpi0 hrtg,
    hrtg, hpi0⟩
  have := hsub hx
  rwa [hv0] at this

-- proof of `pda_t_att` by claude-haiku (fallback, compile round 2)
/-- Every outside component of `Ĥ` has at most `2q + 2` attachment edges.
Proof: `ShortState.Proved.shortening_att` (with `pda_t_props`) gives an
outside component of `H = G[U \ D]` with at least as many; its count is that
of `G` (`ShortState.Proved.ofSet_compVerts`, `ofSet_edgesBetween_card`, all
sets inside `U \ D`); `hok` bounds it by `2q + 2`. -/
theorem pda_t_att (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) (v : Fin G.n) (hv : v ∈ (pdaT G U D B).verts \ B) :
    ((pdaT G U D B).toM.edgesBetween ((pdaT G U D B).outComp B v) B).card ≤ 2 * pdQ k + 2 := by
  have hok' := hok
  unfold pdaTupleOK at hok'
  obtain ⟨-, -, hBUD, -, hpiI, hdeg⟩ := hok'
  have hwf0 : (ShortState.ofSet G.toM (U \ D)).WF := ShortState.Proved.ofSet_wf G.toM (U \ D)
  have hB0 : B ⊆ (ShortState.ofSet G.toM (U \ D)).verts := hBUD
  have hpi0 : (ShortState.ofSet G.toM (U \ D)).toM.InPi 1
      ((ShortState.ofSet G.toM (U \ D)).verts \ B) := by
    rw [show (ShortState.ofSet G.toM (U \ D)).verts = U \ D from rfl]
    exact (ShortState.Proved.ofSet_inPi G.toM (U \ D) 1 Finset.sdiff_subset).mpr hpiI
  have hrtg := (pda_shortenOf_spec B (ShortState.ofSet G.toM (U \ D))).1
  obtain ⟨w, hw, hle⟩ := ShortState.Proved.shortening_att 1 B hwf0 hB0 hpi0 hrtg v hv
  have hcomp : (ShortState.ofSet G.toM (U \ D)).outComp B w =
      G.toM.compVerts ((U \ D) \ B) w := by
    unfold ShortState.outComp
    exact ShortState.Proved.ofSet_compVerts G.toM (U \ D) Finset.sdiff_subset w
  have hXsub : G.toM.compVerts ((U \ D) \ B) w ⊆ U \ D := by
    classical
    unfold MGraph.compVerts
    exact fun x hx => Finset.sdiff_subset (Finset.mem_of_mem_filter x hx)
  have hsz : ((ShortState.ofSet G.toM (U \ D)).toM.edgesBetween
      ((ShortState.ofSet G.toM (U \ D)).outComp B w) B).card =
      (G.toM.edgesBetween (G.toM.compVerts ((U \ D) \ B) w) B).card := by
    rw [hcomp]
    exact ShortState.Proved.ofSet_edgesBetween_card G.toM (U \ D) hXsub hBUD
  rw [hsz] at hle
  exact hle.trans (hdeg w hw)

-- proof of `pda_comp_size` by claude-haiku (fallback, compile round 2)
/-- An outside component of `Ĥ` has at most `19 q` vertices, edges and
attachment edges together.
Proof: `T = outComp B v` for some `v ∈ t.verts \ B` (`MGraph.outComps`,
`ShortState.outComp`). Its excess is at most `0` beyond one: from
`InPi 1` (`pda_t_props`), `|E(T)| ≤ |T|` (`MGraph.famInPi_comp_bound`, the
edges inside `T` are `compEdges`, `MGraph.famCompEdges_eq`).
`ShortState.Proved.shortening_size` with `p ≤ 2q + 2` (`pda_t_att`) and
`e ≤ 1` gives `|T| ≤ max(1, 8q + 8)`. Sum with `q ≥ 32` (`pdt_pdQ_ge`):
`(8q + 8) + (8q + 8) + (2q + 2) ≤ 19q`; `omega` after casting. -/
theorem pda_comp_size (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) (T : Finset (Fin G.n))
    (hT : T ∈ (pdaT G U D B).toM.outComps (pdaT G U D B).verts B) :
    T.card + ((pdaT G U D B).toM.edgesIn T).card +
      ((pdaT G U D B).toM.edgesBetween T B).card ≤ 19 * pdQ k := by
  unfold MGraph.outComps at hT
  obtain ⟨v, hv, hTv⟩ := Finset.mem_image.mp hT
  subst hTv
  obtain ⟨hwf, hred, -, -, hpiT, -, -⟩ := pda_t_props G U A0 k D B hok
  have hatt := pda_t_att G U A0 k D B hok v hv
  obtain ⟨-, hsz2⟩ := ShortState.Proved.shortening_size B hwf hred v hv
  have hb := MGraph.famInPi_comp_bound (pdaT G U D B).toM hpiT hv
  have hce : (pdaT G U D B).toM.compEdges ((pdaT G U D B).verts \ B) v =
      (pdaT G U D B).toM.edgesIn ((pdaT G U D B).toM.compVerts ((pdaT G U D B).verts \ B) v) :=
    MGraph.famCompEdges_eq (pdaT G U D B).toM _ v
  have hoc : (pdaT G U D B).outComp B v =
      (pdaT G U D B).toM.compVerts ((pdaT G U D B).verts \ B) v := rfl
  rw [hoc] at hatt hsz2
  rw [hce] at hsz2
  have hq := pdt_pdQ_ge k
  rcases le_max_iff.mp hsz2 with h | h <;> omega

/-! ## `q`, `j`, `h` -/

/-- `log₂ q = pdLogQ k`.
Proof: `unfold pdQ`; `Nat.log_pow` (base `2 > 1`). -/
theorem pda_log_pdQ (k : ℕ) : Nat.log 2 (pdQ k) = pdLogQ k := by
  unfold pdQ
  exact Nat.log_pow (by norm_num) _

/-- `2^j = q^2`.
Proof: `unfold pdaJ`; `pda_log_pdQ`; `pdQ k = 2^(pdLogQ k)`; `pow_mul`, `mul_comm`. -/
theorem pda_two_pow_J (k : ℕ) : 2 ^ pdaJ k = pdQ k ^ 2 := by
  unfold pdaJ
  rw [pda_log_pdQ, pow_mul, pdQ, ← pow_mul, ← pow_mul, mul_comm]

-- proof of `pda_J_bounds` by claude-haiku (fallback, compile round 1)
/-- `2 ≤ j ≤ 2q`.
Proof: `pdLogQ k ≥ 5` (`unfold pdLogQ logQ`, `le_max_left`), so `j ≥ 10`;
`pdLogQ k < 2^(pdLogQ k) = pdQ k` (`Nat.lt_two_pow_self`). -/
theorem pda_J_bounds (k : ℕ) : 2 ≤ pdaJ k ∧ pdaJ k ≤ 2 * pdQ k := by
  have hq := pdt_pdQ_ge k
  unfold pdaJ
  have h1 : 0 < Nat.log 2 (pdQ k) := by
    first
    | (apply Nat.log_pos <;> omega)
    | exact Nat.log_pos (by norm_num) (by omega)
  have h2 : Nat.log 2 (pdQ k) ≤ pdQ k := by
    first
    | exact Nat.log_le_self _ _
    | exact (Nat.log_lt_self _ (by omega)).le
  constructor <;> omega

/-- The frequency bound of `thm:sparsify` with `j = 2 log₂ q` is `Δ = 6^8 q^{16}`.
Proof: `pda_two_pow_J`, `pow_mul`: `2^(8 j) = (2^j)^8 = q^16`. -/
theorem pda_freq_eq (k : ℕ) : 6 ^ 8 * 2 ^ (8 * pdaJ k) = 6 ^ 8 * pdQ k ^ 16 := by
  rw [mul_comm 8, pow_mul, pda_two_pow_J, ← pow_mul]

-- proof of `pda_H_le` by claude-haiku (fallback, compile round 1)
/-- `h ≤ 8kq` for a tuple.
Proof: `unfold pdaH`; `k - |D| ≤ k`, `|B| ≤ 7kq` (`hok`); `k ≤ kq` as
`q ≥ 1` (`pdt_pdQ_ge`); `nlinarith`. -/
theorem pda_H_le (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) : pdaH k D B ≤ 8 * k * pdQ k := by
  have hok' := hok
  unfold pdaTupleOK at hok'
  obtain ⟨-, -, -, hB7, -, -⟩ := hok'
  have hq := pdt_pdQ_ge k
  unfold pdaH
  have hkq : k ≤ k * pdQ k := by nlinarith
  have hsub : k - D.card ≤ k := Nat.sub_le _ _
  nlinarith [hsub, hB7, hkq]

-- proof of `pda_logQ_spec` by claude-haiku (fallback, compile round 1)
/-- What `pdLogQ k = L` satisfies: `5 ≤ L ≤ k + 5`; `2^{19 L} ≤ s(k)` or
`L = 5`; and no `i` with `L < i ≤ k + 5` has `2^{19 i} ≤ s(k)`.
Proof: `unfold pdLogQ logQ`; let `i = Nat.findGreatest (5 ≤ · ∧ P ·) (k + 5)`
(`P i = 2^{19 i} ≤ s(k)`). `Nat.findGreatest_le` gives `i ≤ k + 5`. If
`i = 0` (`Nat.findGreatest_eq_zero_iff`), `max 5 0 = 5`, and no `i' ≤ k + 5`
with `5 ≤ i'` has `P i'`. Otherwise `Nat.findGreatest_spec` gives
`5 ≤ i ∧ P i`, `max 5 i = i`, and `Nat.findGreatest_is_greatest` the last
claim. -/
theorem pda_logQ_spec (k : ℕ) :
    5 ≤ pdLogQ k ∧ pdLogQ k ≤ k + 5 ∧
      ((2 : ℝ) ^ (19 * pdLogQ k) ≤ sfun k ∨ pdLogQ k = 5) ∧
      ∀ i, pdLogQ k < i → i ≤ k + 5 → ¬ (2 : ℝ) ^ (19 * i) ≤ sfun k := by
  classical
  have hdef : pdLogQ k = max 5 (Nat.findGreatest
      (fun i => 5 ≤ i ∧ (2 : ℝ) ^ (19 * i) ≤ sfun k) (k + 5)) := rfl
  rw [hdef]
  have hle : Nat.findGreatest (fun i => 5 ≤ i ∧ (2 : ℝ) ^ (19 * i) ≤ sfun k) (k + 5) ≤ k + 5 :=
    Nat.findGreatest_le _
  by_cases h : ∃ m, m ≤ k + 5 ∧ (5 ≤ m ∧ (2 : ℝ) ^ (19 * m) ≤ sfun k)
  · obtain ⟨m, hm1, hm2⟩ := h
    obtain ⟨h5, hPF⟩ := Nat.findGreatest_spec
      (P := fun i => 5 ≤ i ∧ (2 : ℝ) ^ (19 * i) ≤ sfun k) hm1 hm2
    rw [max_eq_right h5]
    exact ⟨h5, hle, Or.inl hPF, fun i hi hik hPi =>
      Nat.findGreatest_is_greatest hi hik ⟨by omega, hPi⟩⟩
  · have hF0 : Nat.findGreatest (fun i => 5 ≤ i ∧ (2 : ℝ) ^ (19 * i) ≤ sfun k) (k + 5) = 0 := by
      rw [Nat.findGreatest_eq_zero_iff]
      intro m _ hle' hP'
      exact h ⟨m, hle', hP'⟩
    rw [hF0]
    have h5 : max 5 0 = 5 := rfl
    rw [h5]
    exact ⟨le_refl _, by omega, Or.inr rfl, fun i hi hik hPi => h ⟨i, hik, by omega, hPi⟩⟩

-- proof of `pda_pdQ_cases` by claude-haiku (fallback, compile round 1)
/-- The two cases for `q`: `q^{19} ≤ s(k) < (2q)^{19}`, or `q = 32` and
`s(k) < 32^{19}`.
Proof: `pda_logQ_spec` with `L = pdLogQ k`, `q = 2^L` (`pdQ`, `push_cast`,
`← pow_mul`: `q^19 = 2^{19 L}`, `(2q)^19 = 2^{19 (L + 1)}`). If
`2^{19 L} ≤ s(k)`: first case; for `s < 2^{19(L+1)}`, if `L + 1 ≤ k + 5` use
the last claim, else `L = k + 5` and `s(k) ≤ k + 2 < 2^{19(k+6)}`
(`pda_sfun_le`, `one_add_mul_le_pow`-style or `Nat.lt_two_pow_self` cast).
Otherwise `L = 5`, `q = 32`, and `¬ 2^{95} ≤ s(k)` gives `s(k) < 32^{19}`. -/
theorem pda_pdQ_cases (k : ℕ) :
    (((pdQ k : ℝ)) ^ 19 ≤ sfun k ∧ sfun k < (2 * (pdQ k : ℝ)) ^ 19) ∨
      (pdQ k = 32 ∧ sfun k < (32 : ℝ) ^ 19) := by
  obtain ⟨h5, hLk, hcase, hlast⟩ := pda_logQ_spec k
  have hq : (pdQ k : ℝ) = (2 : ℝ) ^ (pdLogQ k) := by
    unfold pdQ
    norm_num
  by_cases hc : (2 : ℝ) ^ (19 * pdLogQ k) ≤ sfun k
  · left
    refine ⟨?_, ?_⟩
    · rw [hq, ← pow_mul, mul_comm]
      exact hc
    · rw [hq, show (2 : ℝ) * (2 : ℝ) ^ (pdLogQ k) = (2 : ℝ) ^ (pdLogQ k + 1) by ring,
        ← pow_mul, mul_comm]
      by_cases hL : pdLogQ k + 1 ≤ k + 5
      · exact not_le.mp (hlast (pdLogQ k + 1) (by omega) hL)
      · have hLk' : pdLogQ k = k + 5 := by omega
        rw [hLk']
        have h1 : k + 2 < 2 ^ (k + 2) := by
          first
          | exact Nat.lt_two_pow_self
          | exact Nat.lt_two_pow _
          | exact Nat.lt_two_pow_self _
        have h2 : 2 ^ (k + 2) ≤ 2 ^ (19 * (k + 5 + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hN : k + 2 < 2 ^ (19 * (k + 5 + 1)) := lt_of_lt_of_le h1 h2
        have hR : ((k : ℝ) + 2) < (2 : ℝ) ^ (19 * (k + 5 + 1)) := by
          exact_mod_cast hN
        have hS := pda_sfun_le (k : ℝ) (by positivity)
        exact lt_of_le_of_lt hS hR
  · have hL5 : pdLogQ k = 5 := by
      rcases hcase with h | h
      · exact absurd h hc
      · exact h
    right
    refine ⟨?_, ?_⟩
    · unfold pdQ
      rw [hL5]
      norm_num
    · have h95 : (2 : ℝ) ^ (19 * pdLogQ k) = (32 : ℝ) ^ 19 := by
        rw [hL5]
        norm_num
      rw [← h95]
      exact not_le.mp hc

-- proof of `pda_pdQ_le` by claude-haiku (fallback, compile round 1)
/-- `q ≤ k + 32`.
Proof: `pda_pdQ_cases`. First case: `q ≤ q^{19} ≤ s(k) ≤ k + 2`
(`pda_sfun_le`, `le_self_pow₀`); cast back with `exact_mod_cast`. Second case:
`q = 32`. -/
theorem pda_pdQ_le (k : ℕ) : pdQ k ≤ k + 32 := by
  rcases pda_pdQ_cases k with ⟨h1, _⟩ | ⟨h1, _⟩
  · have hr : (32 : ℝ) ≤ (pdQ k : ℝ) := by exact_mod_cast pdt_pdQ_ge k
    have hpow : (pdQ k : ℝ) ≤ ((pdQ k : ℝ)) ^ 19 := by
      first
      | exact le_self_pow₀ (by linarith) (by norm_num)
      | exact le_self_pow (by linarith) (by norm_num)
    have hS := pda_sfun_le (k : ℝ) (Nat.cast_nonneg k)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hR : (pdQ k : ℝ) ≤ ((k + 32 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  · omega

-- proof of `pda_x_nonneg` by claude-haiku (fallback, compile round 1)
/-- `x ≥ 0`.
Proof: `unfold pdaX`; `div_nonneg` with `Real.rpow_nonneg` and
`sfun k ≥ 1 > 0` (`pda_sfun_ge_one`). -/
theorem pda_x_nonneg (k : ℕ) : 0 ≤ pdaX k := by
  unfold pdaX
  apply div_nonneg (Nat.cast_nonneg _)
  first
  | exact Real.rpow_nonneg (by unfold sfun; exact Real.sqrt_nonneg _) _
  | (unfold sfun; positivity)

-- proof of `pda_kq_le` by claude-haiku (fallback, compile round 1)
/-- `k / q ≤ 2x`.
Proof: let `σ = s(k)^{1/19} > 0`. By `pda_pdQ_cases`: in the first case
`σ < 2q` (`Real.rpow_lt_rpow` with exponent `1/19` applied to
`s < (2q)^{19}`, and `((2q)^{19})^{1/19} = 2q`, `Real.pow_rpow_inv_natCast`);
in the second, `σ < 32 = q`. Either way `σ ≤ 2q`, so
`k/q ≤ 2k/σ` (`div_le_div_iff₀`, `nlinarith`). -/
theorem pda_kq_le (k : ℕ) : (k : ℝ) / pdQ k ≤ 2 * pdaX k := by
  have hr : (32 : ℝ) ≤ (pdQ k : ℝ) := by exact_mod_cast pdt_pdQ_ge k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs0 : 0 < sfun k := by
    unfold sfun
    apply Real.sqrt_pos.mpr
    apply Real.logb_pos (by norm_num)
    linarith
  have hbound : sfun k ≤ (2 * (pdQ k : ℝ)) ^ 19 := by
    rcases pda_pdQ_cases k with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.le
    · have h32 : (32 : ℝ) ≤ 2 * (pdQ k : ℝ) := by linarith
      have : (32 : ℝ) ^ 19 ≤ (2 * (pdQ k : ℝ)) ^ 19 := by gcongr
      linarith
  have hsq : sfun k ^ ((1 : ℝ) / 19) ≤ 2 * (pdQ k : ℝ) := by
    have e : ((2 * (pdQ k : ℝ)) ^ 19) ^ ((1 : ℝ) / 19) = 2 * (pdQ k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 2 * (pdQ k : ℝ) by positivity)]
      norm_num
    rw [← e]
    exact Real.rpow_le_rpow hs0.le hbound (by norm_num)
  have hr0 : 0 < sfun k ^ ((1 : ℝ) / 19) := Real.rpow_pos_of_pos hs0 _
  have hq0 : (0 : ℝ) < (pdQ k : ℝ) := by linarith
  have hqne : (pdQ k : ℝ) ≠ 0 := ne_of_gt hq0
  unfold pdaX
  have h1 : (k : ℝ) / (2 * (pdQ k : ℝ)) ≤ (k : ℝ) / sfun k ^ ((1 : ℝ) / 19) := by
    first
    | exact div_le_div_of_nonneg_left hk0 hr0 hsq
    | gcongr
  have h2 : (k : ℝ) / (pdQ k : ℝ) = 2 * ((k : ℝ) / (2 * (pdQ k : ℝ))) := by
    first
    | (field_simp; ring)
    | field_simp
  rw [h2]
  linarith

-- proof of `pda_kq26_le` by claude-haiku (fallback, compile round 1)
/-- `k q^{18} / s(k) ≤ 32^{19} x`.
Proof: `pda_pdQ_cases`. First case: `q ≤ σ = s^{1/19}` (as `q^{19} ≤ s`,
`Real.rpow_le_rpow`), so `q^{18} σ ≤ σ^{19} = s` and `k q^{18}/s ≤ k/σ`.
Second case: `q = 32`, `s ≥ 1` (`pda_sfun_ge_one`), `σ < 32`, so
`k 32^{18}/s ≤ 32^{18} k ≤ 32^{19} k/σ`. `div_le_div_iff₀`, `nlinarith`. -/
theorem pda_kq26_le (k : ℕ) : (k : ℝ) * (pdQ k : ℝ) ^ 18 / sfun k ≤ (32 : ℝ) ^ 19 * pdaX k := by
  have hr : (32 : ℝ) ≤ (pdQ k : ℝ) := by exact_mod_cast pdt_pdQ_ge k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : 1 ≤ sfun k := by
    unfold sfun
    have hl : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 2) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr (by rw [Real.rpow_one]; linarith)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) := Real.sqrt_le_sqrt hl
  have hs0 : 0 < sfun k := by linarith
  have hrpow : (sfun k ^ ((1 : ℝ) / 19)) ^ 19 = sfun k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hr1 : 1 ≤ sfun k ^ ((1 : ℝ) / 19) := Real.one_le_rpow hs1 (by norm_num)
  have hrpos : 0 < sfun k ^ ((1 : ℝ) / 19) := by linarith
  have hkey : (pdQ k : ℝ) ^ 18 ≤ (32 : ℝ) ^ 19 * (sfun k ^ ((1 : ℝ) / 19)) ^ 18 := by
    have hp : 0 ≤ (sfun k ^ ((1 : ℝ) / 19)) ^ 18 := by positivity
    have h26 : (1 : ℝ) ≤ (sfun k ^ ((1 : ℝ) / 19)) ^ 18 := by
      first
      | exact one_le_pow₀ hr1
      | exact one_le_pow_of_one_le' hr1 18
      | exact one_le_pow_of_one_le hr1 18
    rcases pda_pdQ_cases k with ⟨h1, _⟩ | ⟨h1, _⟩
    · have e : ((pdQ k : ℝ) ^ 19) ^ ((1 : ℝ) / 19) = (pdQ k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ (pdQ k : ℝ) by positivity)]
        norm_num
      have hqr : (pdQ k : ℝ) ≤ sfun k ^ ((1 : ℝ) / 19) := by
        calc (pdQ k : ℝ) = ((pdQ k : ℝ) ^ 19) ^ ((1 : ℝ) / 19) := e.symm
          _ ≤ sfun k ^ ((1 : ℝ) / 19) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hq26 : (pdQ k : ℝ) ^ 18 ≤ (sfun k ^ ((1 : ℝ) / 19)) ^ 18 := by
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left h26 (show (0 : ℝ) ≤ (32 : ℝ) ^ 19 by norm_num)]
    · have hq32 : (pdQ k : ℝ) = 32 := by exact_mod_cast h1
      rw [hq32]
      nlinarith [mul_le_mul_of_nonneg_left h26 (show (0 : ℝ) ≤ (32 : ℝ) ^ 19 by norm_num)]
  unfold pdaX
  generalize hR : sfun k ^ ((1 : ℝ) / 19) = r at hkey hrpow hrpos ⊢
  rw [← hrpow, mul_div_assoc']
  first
  | rw [div_le_div_iff₀ (by positivity) (by positivity)]
  | rw [div_le_div_iff (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hkey (mul_nonneg hk0 hrpos.le)]

-- proof of `pda_Nst_bounds` by claude-haiku (fallback, compile round 1)
/-- `n* ≤ c₀ k q^{18}` with `c₀ = 21 + 472 · 6^8`, and `k ≤ n*` when `k ≥ 1`.
Proof: `unfold pdNStar`; `q ≤ q^{18}` (`q ≥ 1`); `push_cast`; `nlinarith`; for
`k ≤ n*`: `k ≤ 7kq`. -/
theorem pda_Nst_bounds (k : ℕ) :
    ((pdNStar k (pdQ k) : ℕ) : ℝ) ≤ (21 + 472 * 6 ^ 8 : ℝ) * k * (pdQ k : ℝ) ^ 18 ∧
      k ≤ pdNStar k (pdQ k) := by
  have hq := pdt_pdQ_ge k
  have hqq : pdQ k ≤ pdQ k ^ 18 := Nat.le_self_pow (by norm_num) _
  have hkq : k * pdQ k ≤ k * pdQ k ^ 18 := Nat.mul_le_mul_left k hqq
  have hq17 : pdQ k ^ 17 ≤ pdQ k ^ 18 := pow_le_pow_right₀ (by omega) (by norm_num)
  have hkq17 : k * pdQ k ^ 17 ≤ k * pdQ k ^ 18 := Nat.mul_le_mul_left k hq17
  have he : 2 * (6 ^ 8 * pdQ k ^ 16) * (8 * k * pdQ k) = 16 * 6 ^ 8 * (k * pdQ k ^ 17) := by ring
  have hN : pdNStar k (pdQ k) ≤ (21 + 472 * 6 ^ 8) * k * pdQ k ^ 18 := by
    unfold pdNStar pdMStar
    rw [he]
    nlinarith [hkq, hkq17]
  constructor
  · exact_mod_cast hN
  · unfold pdNStar pdMStar
    nlinarith [Nat.mul_le_mul_left k (show 1 ≤ pdQ k by omega),
      Nat.zero_le (152 * 6 ^ 8 * k * pdQ k ^ 18)]

/-! ## The bound shape `pdaBnd` -/

/-- `pdaBnd` is the frozen bound.
Proof: `unfold pdaBnd pdaX`; `mul_div_assoc`. -/
theorem pda_bnd_target (C : ℕ) (G : Graph) (k : ℕ) :
    pdaBnd C G k =
      (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C := by
  unfold pdaBnd pdaX
  rw [mul_div_assoc]

-- proof of `pda_Bnd_basic` by claude-haiku (fallback, compile round 1)
/-- `pdaBnd` is monotone in `C`, at least `1`, at least `P^C` and at least
`2^{C x}`.
Proof: `pda_bnd_mono` (`pda_x_nonneg`, `P ≥ 2`); `one_le_mul_of_one_le_of_one_le`
with `Real.one_le_rpow` and `one_le_pow₀`; `le_mul_of_one_le_left` /
`le_mul_of_one_le_right`. -/
theorem pda_Bnd_basic (G : Graph) (k a c : ℕ) (hac : a ≤ c) :
    pdaBnd a G k ≤ pdaBnd c G k ∧ 1 ≤ pdaBnd a G k ∧ ((G.size : ℝ) + 2) ^ a ≤ pdaBnd a G k ∧
      (2 : ℝ) ^ ((a : ℝ) * pdaX k) ≤ pdaBnd a G k := by
  have hx := pda_x_nonneg k
  have hP : (1 : ℝ) ≤ (G.size : ℝ) + 2 := by
    have := (Nat.cast_nonneg G.size : (0 : ℝ) ≤ G.size)
    linarith
  have hE : ∀ C : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * pdaX k) := fun C =>
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg C) hx)
  have hPow : ∀ C : ℕ, (1 : ℝ) ≤ ((G.size : ℝ) + 2) ^ C := fun C => by
    first
    | exact one_le_pow₀ hP
    | exact one_le_pow_of_one_le' hP C
    | exact one_le_pow_of_one_le hP C
  have hmono : ((G.size : ℝ) + 2) ^ a ≤ ((G.size : ℝ) + 2) ^ c := by
    first
    | exact pow_le_pow_right₀ hP hac
    | exact pow_le_pow_right hP hac
    | gcongr
  have hexp : (2 : ℝ) ^ ((a : ℝ) * pdaX k) ≤ (2 : ℝ) ^ ((c : ℝ) * pdaX k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hac) hx)
  unfold pdaBnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_le_mul hexp hmono (by positivity) (by positivity)
  · nlinarith [hE a, hPow a]
  · exact le_mul_of_one_le_left (by positivity) (hE a)
  · exact le_mul_of_one_le_right (by positivity) (hPow a)

-- proof of `pda_Bnd_add` by claude-haiku (fallback, compile round 1)
/-- Sums of `pdaBnd` bounds.
Proof: `pda_bnd_add` with `x = pdaX k` (`pda_x_nonneg`), `P = size + 2 ≥ 2`,
then `pda_bnd_mono` to `C = a + c + 1`. -/
theorem pda_Bnd_add (G : Graph) (k a c : ℕ) (u w : ℝ) (hu : u ≤ pdaBnd a G k)
    (hw : w ≤ pdaBnd c G k) : u + w ≤ pdaBnd (a + c + 1) G k := by
  have hx := pda_x_nonneg k
  have hP : (2 : ℝ) ≤ (G.size : ℝ) + 2 := by
    have := (Nat.cast_nonneg G.size : (0 : ℝ) ≤ G.size)
    linarith
  have hBa1 : 1 ≤ pdaBnd a G k := (pda_Bnd_basic G k a a le_rfl).2.1
  have hBc1 : 1 ≤ pdaBnd c G k := (pda_Bnd_basic G k c c le_rfl).2.1
  have hx1 : (1 : ℝ) ≤ (2 : ℝ) ^ (pdaX k) := Real.one_le_rpow (by norm_num) hx
  have hK : 2 ≤ (2 : ℝ) ^ (pdaX k) * ((G.size : ℝ) + 2) := by nlinarith
  have hid : pdaBnd (a + c + 1) G k = pdaBnd a G k * pdaBnd c G k *
      ((2 : ℝ) ^ (pdaX k) * ((G.size : ℝ) + 2)) := by
    unfold pdaBnd
    rw [show ((a + c + 1 : ℕ) : ℝ) * pdaX k = ((a : ℝ) * pdaX k + (c : ℝ) * pdaX k) + pdaX k
      by push_cast; ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    ring
  have hBB : 1 ≤ pdaBnd a G k * pdaBnd c G k := one_le_mul_of_one_le_of_one_le hBa1 hBc1
  rw [hid]
  nlinarith [mul_nonneg (sub_nonneg.mpr hBa1) (sub_nonneg.mpr hBc1),
    mul_nonneg (sub_nonneg.mpr hK) (by linarith : (0 : ℝ) ≤ pdaBnd a G k * pdaBnd c G k)]

-- proof of `pda_Bnd_mul` by claude-haiku (fallback, compile round 1)
/-- Products of `pdaBnd` bounds (non-negative factors).
Proof: `pda_bnd_mul`, then `pda_bnd_mono` to `C = a + c`. -/
theorem pda_Bnd_mul (G : Graph) (k a c : ℕ) (u w : ℝ) (hu0 : 0 ≤ u) (hw0 : 0 ≤ w)
    (hu : u ≤ pdaBnd a G k) (hw : w ≤ pdaBnd c G k) : u * w ≤ pdaBnd (a + c) G k := by
  have heq : pdaBnd (a + c) G k = pdaBnd a G k * pdaBnd c G k := by
    unfold pdaBnd
    rw [show ((a + c : ℕ) : ℝ) * pdaX k = (a : ℝ) * pdaX k + (c : ℝ) * pdaX k by push_cast; ring]
    rw [Real.rpow_add (by norm_num)]
    ring
  rw [heq]
  exact mul_le_mul hu hw hw0 (le_trans hu0 hu)

-- proof of `pda_k_lt_n` by claude-haiku (fallback, compile round 1)
/-- Under `CompPre`, `k + 1 ≤ n` and so `k + 1 ≤ |I|` and `P = |I| + 2 ≥ 3`.
Proof: `A₀ ⊆ univ` gives `k + 1 = |A₀| ≤ n` (`card_le_univ`, `Fintype.card_fin`);
`Graph.size = n + m`; `omega`. -/
theorem pda_k_lt_n (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
    (hpre : CompPre PiPD G U A0 k) : k + 1 ≤ G.n ∧ k + 1 ≤ G.size := by
  obtain ⟨-, hcard, -⟩ := hpre
  have h1 : A0.card ≤ G.n := by
    have := Finset.card_le_univ A0
    simpa using this
  have hsz : G.size = G.n + G.m := rfl
  constructor
  · omega
  · omega

/-! ## Time -/

-- proof of `pda_markOf_m_le` by claude-haiku (fallback, compile round 1)
/-- The marking used by the structural trial has at most `n` witnesses.
Proof: `rtr_markOf_valid` (`G[U \ A₀] ∈ Π_1` from `hpre.2.2`, `PiPD`;
`U \ A₀` misses `A₀ \ D`, `disjoint_sdiff_self_left`-style) and
`rtr_markValid_m_le`. -/
theorem pda_markOf_m_le (G : Graph) (U A0 : Finset (Fin G.n)) (k q : ℕ)
    (hpre : CompPre PiPD G U A0 k) (D : Finset (Fin G.n)) :
    (markOf G (U \ A0) (A0 \ D) 1 q).m ≤ G.n := by
  have hXA : Disjoint (U \ A0) (A0 \ D) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx').1
  exact rtr_markValid_m_le G (U \ A0) (A0 \ D) 1 q _
    (rtr_markOf_valid G (U \ A0) (A0 \ D) 1 q hpre.2.2 hXA)

-- proof of `pda_loop_time_succ` by claude-haiku (fallback, compile round 3)
/-- One round of the trial loop costs a `step` and two draws of cost at most
`n + 1` and `m + 1`, on top of the rest.
Proof: `unfold trialLoop` (the `fuel + 1` case); `simp only [Prog.time_bind]`;
split on `k - |D| = 0` and on the marking test. The draw costs are
`(o.m - 1) + 1 ≤ n + 1` (`hm`) and `(L.length - 1) + 1 ≤ m + 1` where
`L = (edgesBetween W A).toList` has length `≤ m` (`Finset.length_toList`,
`card_le_univ`); split on `L[j]?`; the recursive call by `hrec`; `push_cast`,
`linarith` with `0 ≤ R`. -/
theorem pda_loop_time_succ (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k q e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ)
    (fuel : ℕ) (D : Finset (Fin G.n)) (R : ℝ) (hR : 0 ≤ R)
    (hm : (markOf G (U \ A0) (A0 \ D) 1 q).m ≤ G.n)
    (hrec : ∀ D' : Finset (Fin G.n),
      (((trialLoop G U A0 k q 1 e stop pre fuel D').time (withTape M ρ) : ℕ) : ℝ) ≤ R) :
    (((trialLoop G U A0 k q 1 e stop pre (fuel + 1) D).time (withTape M ρ) : ℕ) : ℝ) ≤
      (M.cost (DelOps.step G) : ℝ) + ((G.n : ℝ) + G.m + 2) + R := by
  have hstep : (withTape M ρ).cost (WithCoins.det (DelOps.step G)) = M.cost (DelOps.step G) := rfl
  have hsamp : ∀ (p n : ℕ), (withTape M ρ).cost (WithCoins.sample (Q := DelOps) p n) = n + 1 :=
    fun p n => rfl
  have hLlen : ∀ W : Finset (Fin G.n), ((G.toM.edgesBetween W (A0 \ D)).toList).length ≤ G.m := by
    intro W
    rw [Finset.length_toList]
    exact (Finset.card_le_univ _).trans (by simp)
  have hgenR : ∀ c a l T : ℕ, ∀ R' : ℝ, 1 ≤ a → a ≤ G.n → l ≤ G.m → (T : ℝ) ≤ R' →
      ((c + (a - 1 + 1 + (l - 1 + 1 + T)) : ℕ) : ℝ) ≤ (c : ℝ) + G.n + G.m + 2 + R' := by
    intro c a l T R' ha han hl hT
    have hnat : c + (a - 1 + 1 + (l - 1 + 1 + T)) ≤ c + G.n + G.m + 2 + T := by omega
    exact le_trans (Nat.cast_le.mpr hnat) (by push_cast; linarith)
  have hgenR0 : ∀ c a l : ℕ, 1 ≤ a → a ≤ G.n → l ≤ G.m →
      ((c + (a - 1 + 1 + (l - 1 + 1)) : ℕ) : ℝ) ≤ (c : ℝ) + G.n + G.m + 2 := by
    intro c a l ha han hl
    have hnat : c + (a - 1 + 1 + (l - 1 + 1)) ≤ c + G.n + G.m + 2 := by omega
    exact_mod_cast hnat
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hmm : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  rw [trialLoop]
  by_cases hk : k - D.card = 0
  · simp only [detQ, Prog.time_bind, Prog.time_lift, hstep, hk, ↓reduceIte, Prog.time_pure, add_zero]
    push_cast
    linarith
  · by_cases hq : q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) 1 q).m
    · have hom : 1 ≤ (markOf G (U \ A0) (A0 \ D) 1 q).m :=
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hq)
      simp only [detQ, Prog.time_bind, Prog.time_lift, Prog.eval_lift, hstep, hk, hq, ↓reduceIte,
        draw, hsamp, Prog.time_pure, Prog.time_bind]
      split
      · simp only [Prog.time_pure, add_zero]
        exact le_trans (hgenR0 _ _ _ hom hm (hLlen _)) (by linarith)
      · exact le_trans (hgenR _ _ _ _ _ hom hm (hLlen _) (hrec _)) (by linarith)
    · simp only [detQ, Prog.time_bind, Prog.time_lift, hstep, hk, hq, ↓reduceIte, Prog.time_pure,
        add_zero]
      push_cast
      linarith

-- proof of `pda_loop_time` by claude-haiku (fallback, compile round 1)
/-- The trial loop with `fuel` rounds costs at most
`fuel · (cost(step) + n + m + 2)`.
Proof: induction on `fuel` generalising `D`; `0` rounds cost `0`
(`trialLoop`, `Prog.time_pure`); `pda_loop_time_succ` with
`hm = pda_markOf_m_le`; `push_cast`; `ring_nf`/`linarith`. -/
theorem pda_loop_time (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k q e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ)
    (hpre : CompPre PiPD G U A0 k) :
    ∀ (fuel : ℕ) (D : Finset (Fin G.n)),
      (((trialLoop G U A0 k q 1 e stop pre fuel D).time (withTape M ρ) : ℕ) : ℝ) ≤
        fuel * ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro D
    simp [trialLoop]
  | succ f ih =>
    intro D
    have hm := pda_markOf_m_le G U A0 k q hpre D
    have hR : (0 : ℝ) ≤ (f : ℝ) * ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2) := by
      positivity
    have h := pda_loop_time_succ M ρ G U A0 k q e stop pre f D
      ((f : ℝ) * ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2)) hR hm ih
    have hsplit : ((f + 1 : ℕ) : ℝ) * ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2) =
        ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2) +
          (f : ℝ) * ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2) := by
      push_cast
      ring
    rw [hsplit]
    linarith

-- proof of `pda_struct_bnd` by claude-haiku (fallback, compile round 1)
/-- The structural trial costs at most `2^{C x} P^C`.
Proof: `hM.step_cost` gives `Cst`; take `C = Cst + 3`. `structTrial` is
`trialLoop … (k + 2) ∅` (`rfl`), so by `pda_loop_time` the cost is at most
`(k + 2)(P^{Cst} + n + m + 2) ≤ P · 2 P^{Cst + 1} ≤ P^{Cst + 3}`
(`pda_k_lt_n`: `k + 2 ≤ P`, `P ≥ 3`); then `pda_Bnd_basic`. -/
theorem pda_struct_bnd (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ),
      CompPre PiPD G U A0 k →
      (((structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).time (withTape M ρ) : ℕ)
        : ℝ) ≤ pdaBnd C G k := by
  obtain ⟨Cst, hCst⟩ := hM.step_cost
  refine ⟨Cst + 3, ?_⟩
  intro T ρ G U A0 k pre hpre
  have hT : (((trialLoop G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre (k + 2) ∅).time
      (withTape M ρ) : ℕ) : ℝ) ≤
      ((k + 2 : ℕ) : ℝ) * ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2) :=
    pda_loop_time M ρ G U A0 k (pdQ k) 0 (fun D => PiPD G (U \ D)) pre hpre (k + 2) ∅
  have hk := pda_k_lt_n G U A0 k hpre
  have hB := (pda_Bnd_basic G k (Cst + 3) (Cst + 3) le_rfl).2.2.1
  have hcost := hCst G
  have hsz : (G.n : ℝ) + G.m = (G.size : ℝ) := by
    unfold Graph.size
    push_cast
    ring
  have hk' : (k : ℝ) + 1 ≤ (G.size : ℝ) := by exact_mod_cast hk.2
  have hn0 : (0 : ℝ) ≤ (G.size : ℝ) := Nat.cast_nonneg _
  set P : ℝ := (G.size : ℝ) + 2 with hP
  have hP2 : (2 : ℝ) ≤ P := by linarith
  have hPk : (k : ℝ) + 2 ≤ P := by linarith
  have hR0 : (1 : ℝ) ≤ P ^ Cst := by
    first
    | exact one_le_pow₀ (by linarith)
    | exact one_le_pow_of_one_le' (by linarith) _
  have hX : (M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2 ≤ P ^ Cst + P := by
    linarith [hcost, hsz]
  have hX0 : (0 : ℝ) ≤ (M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2 := by positivity
  have hk2 : ((k + 2 : ℕ) : ℝ) ≤ P := by
    push_cast
    linarith
  have hL : ((k + 2 : ℕ) : ℝ) * ((M.cost (DelOps.step G) : ℝ) + G.n + G.m + 2) ≤
      P * (P ^ Cst + P) :=
    mul_le_mul hk2 hX hX0 (by linarith)
  have key : P * (P ^ Cst + P) ≤ P ^ (Cst + 3) := by
    have e : P ^ (Cst + 3) = P * P * P * P ^ Cst := by ring
    rw [e]
    have h3 : 0 ≤ P * P * P - P := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ P) (by nlinarith : (0 : ℝ) ≤ P * P - 1)]
    have h4 : 0 ≤ P * (P * P - P - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP2) (by linarith : (0 : ℝ) ≤ P + 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR0) h3]
  exact le_trans hT (le_trans hL (le_trans key hB))

/-- The sparsifier's output meets its specification on `F(Ĥ, B)`.
Proof: `hM.sparsify_spec` with `j ≥ 2` (`pda_J_bounds`) and sets of size
`≤ 3` (`MGraph.Proved.family_form`); `unfold pdaFams pdaF`. -/
theorem pda_fams_spec (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n)) :
    SparsifyOut (pdaF G U D B) (pdaH k D B) (pdaJ k) (pdaFams M G U k D B) := by
  unfold pdaFams pdaF
  exact hM.sparsify_spec _ _ _ _ (pda_J_bounds k).1
    (fun A hA => ((MGraph.Proved.family_form _ _ _) A hA).1)

-- proof of `pda_h_div_le` by claude-haiku (fallback, compile round 1)
/-- `h / 2^j ≤ 16 x` for a tuple.
Proof: `pda_H_le` (`h ≤ 8kq`), `pda_two_pow_J` (`2^j = q^2`, cast with
`Nat.cast_pow`), so `h/2^j ≤ 8k/q` (`div_le_div_iff₀`); `pda_kq_le`. -/
theorem pda_h_div_le (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) :
    (pdaH k D B : ℝ) / 2 ^ pdaJ k ≤ 16 * pdaX k := by
  have hH : (pdaH k D B : ℝ) ≤ 8 * (k : ℝ) * (pdQ k : ℝ) := by
    have := pda_H_le G U A0 k D B hok
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ pdaJ k = (pdQ k : ℝ) ^ 2 := by
    exact_mod_cast pda_two_pow_J k
  have hq : (32 : ℝ) ≤ (pdQ k : ℝ) := by exact_mod_cast pdt_pdQ_ge k
  have hq0 : (pdQ k : ℝ) ≠ 0 := by positivity
  have hkq := pda_kq_le k
  rw [h2]
  calc (pdaH k D B : ℝ) / (pdQ k : ℝ) ^ 2 ≤ (8 * (k : ℝ) * (pdQ k : ℝ)) / (pdQ k : ℝ) ^ 2 := by
        gcongr
    _ = 8 * ((k : ℝ) / (pdQ k : ℝ)) := by
        field_simp
    _ ≤ 8 * (2 * pdaX k) := by
        gcongr
    _ = 16 * pdaX k := by ring

-- proof of `pda_kept_len_bnd` by claude-haiku (fallback, compile round 1)
/-- At most `2^{16 x}` kept families.
Proof: `List.length_filter_le`, the length bound of `pda_fams_spec`,
`pda_h_div_le`, `Real.rpow_le_rpow_of_exponent_le` (`1 ≤ 2`), and
`pda_Bnd_basic` (`2^{16 x} ≤ pdaBnd 16`); `(2:ℝ)^(16 * x)` is
`(2:ℝ)^((16:ℕ) * x)` after `push_cast`. -/
theorem pda_kept_len_bnd (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) :
    ((pdaKept M G U k D B).length : ℝ) ≤ pdaBnd 16 G k := by
  have hs := (pda_fams_spec M hM G U k D B).1
  have hB : (2 : ℝ) ^ (16 * pdaX k) ≤ pdaBnd 16 G k := by
    have := (pda_Bnd_basic G k 16 16 le_rfl).2.2.2
    push_cast at this
    exact this
  unfold pdaKept
  calc (((pdaFams M G U k D B).filter
          (fun F' => F'.card ≤ 6 ^ 8 * pdQ k ^ 16 * pdaH k D B)).length : ℝ)
        ≤ ((pdaFams M G U k D B).length : ℝ) := by
          exact_mod_cast List.length_filter_le _ _
    _ ≤ (2 : ℝ) ^ ((pdaH k D B : ℝ) / 2 ^ pdaJ k) := hs
    _ ≤ (2 : ℝ) ^ (16 * pdaX k) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (pda_h_div_le G U A0 k D B hok)
    _ ≤ pdaBnd 16 G k := hB

-- proof of `pda_sparsify_arg_le` by claude-haiku (fallback, compile round 1)
/-- The argument of the sparsifier's cost is polynomial:
`|F| + |⋃F| + h + j + 2 ≤ P^9` with `P = |I| + 2`.
Proof: `pda_family_card_le` (`Fintype.card (Fin G.n) = n`,
`Fintype.card {e // e ∈ t.edges} ≤ m`, `Fintype.card_subtype_le`) gives
`|F| ≤ (n + m + 1)^3 ≤ P^3`; `pda_biUnion_card_le` with
`MGraph.Proved.family_form` gives `|⋃F| ≤ 3|F|`; `h ≤ 8kq ≤ 8 P (32 P)`
(`pda_H_le`, `pda_pdQ_le`, `pda_k_lt_n`); `j ≤ 2q ≤ 64 P` (`pda_J_bounds`).
Sum `≤ 4P^3 + 256 P^2 + 64 P + 2 ≤ 326 P^3 ≤ P^9` (`P ≥ 3`, `P^6 ≥ 729`);
`nlinarith`. -/
theorem pda_sparsify_arg_le (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
    (D B : Finset (Fin G.n)) (hpre : CompPre PiPD G U A0 k) (hok : pdaTupleOK G U A0 k D B) :
    ((pdaF G U D B).card : ℝ) + ((pdaF G U D B).biUnion id).card + pdaH k D B + pdaJ k + 2 ≤
      ((G.size : ℝ) + 2) ^ 9 := by
  have hc : (pdaF G U D B).card ≤
      (Fintype.card (Fin G.n) + Fintype.card {e // e ∈ (pdaT G U D B).edges} + 1) ^ 3 :=
    pda_family_card_le (pdaT G U D B).toM (pdaT G U D B).verts B
  have hce : Fintype.card {e // e ∈ (pdaT G U D B).edges} ≤ G.m := by
    have h1 := Fintype.card_subtype_le (fun e : Fin G.m => e ∈ (pdaT G U D B).edges)
    rwa [Fintype.card_fin] at h1
  have hn : Fintype.card (Fin G.n) = G.n := Fintype.card_fin _
  have hFn : (pdaF G U D B).card ≤ (G.size + 1) ^ 3 := by
    refine hc.trans (Nat.pow_le_pow_left ?_ 3)
    unfold Graph.size
    omega
  have hFsets : ∀ A ∈ pdaF G U D B, A.card ≤ 3 := by
    intro A hA
    unfold pdaF at hA
    exact ((MGraph.Proved.family_form _ _ _) A hA).1
  have hU : (((pdaF G U D B).biUnion id).card : ℝ) ≤ 3 * ((pdaF G U D B).card : ℝ) := by
    have := pda_biUnion_card_le (pdaF G U D B) hFsets
    exact_mod_cast this
  have hF : ((pdaF G U D B).card : ℝ) ≤ ((G.size : ℝ) + 1) ^ 3 := by exact_mod_cast hFn
  have hk := pda_k_lt_n G U A0 k hpre
  have hH := pda_H_le G U A0 k D B hok
  have hqN := pda_pdQ_le k
  have hJN := (pda_J_bounds k).2
  have hkS : ((k : ℝ) + 1) ≤ (G.size : ℝ) := by exact_mod_cast hk.2
  have hqS : ((pdQ k : ℕ) : ℝ) ≤ (k : ℝ) + 32 := by exact_mod_cast hqN
  have hhR : ((pdaH k D B : ℕ) : ℝ) ≤ 8 * (k : ℝ) * (pdQ k : ℝ) := by exact_mod_cast hH
  have hjR : ((pdaJ k : ℕ) : ℝ) ≤ 2 * (pdQ k : ℝ) := by exact_mod_cast hJN
  have hS0 : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ (pdQ k : ℝ) := by positivity
  have hkq : (k : ℝ) * (pdQ k : ℝ) ≤ (G.size : ℝ) * ((G.size : ℝ) + 32) :=
    mul_le_mul (by linarith) (by linarith) hq0 hS0
  have hh : (pdaH k D B : ℝ) ≤ 8 * ((G.size : ℝ) * ((G.size : ℝ) + 32)) := by linarith
  have hj : (pdaJ k : ℝ) ≤ 2 * ((G.size : ℝ) + 32) := by linarith
  have hfin : ((pdaF G U D B).card : ℝ) + (((pdaF G U D B).biUnion id).card : ℝ)
      + (pdaH k D B : ℝ) + (pdaJ k : ℝ) + 2 ≤
      4 * ((G.size : ℝ) + 1) ^ 3 + 8 * ((G.size : ℝ) * ((G.size : ℝ) + 32))
        + 2 * ((G.size : ℝ) + 32) + 2 := by linarith
  have final : 4 * ((G.size : ℝ) + 1) ^ 3 + 8 * ((G.size : ℝ) * ((G.size : ℝ) + 32))
      + 2 * ((G.size : ℝ) + 32) + 2 ≤ ((G.size : ℝ) + 2) ^ 9 := by
    nlinarith [pow_nonneg hS0 2, pow_nonneg hS0 3, pow_nonneg hS0 4, pow_nonneg hS0 5,
      pow_nonneg hS0 6, pow_nonneg hS0 7, pow_nonneg hS0 8, pow_nonneg hS0 9]
  linarith [hfin, final]

-- proof of `pda_sparsify_bnd` by claude-haiku (fallback, compile round 2)
/-- The sparsifier costs at most `2^{C x} P^C` on a tuple.
Proof: `hM.sparsify_cost` gives `Csp`; take `C = 16 + 9 Csp + 1`. The cost is
at most `2^{h/2^j} · (arg)^{Csp}`; `2^{h/2^j} ≤ 2^{16 x}` (`pda_h_div_le`,
`Real.rpow_le_rpow_of_exponent_le`) and `(arg)^{Csp} ≤ P^{9 Csp}`
(`pda_sparsify_arg_le`, `pow_le_pow_left₀`, `pow_mul`); `pda_Bnd_mul`. -/
theorem pda_sparsify_bnd (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n)),
      CompPre PiPD G U A0 k → pdaTupleOK G U A0 k D B →
      (M.cost (DelOps.sparsify (pdaF G U D B) (pdaH k D B) (pdaJ k)) : ℝ) ≤ pdaBnd C G k := by
  obtain ⟨Csp, hsp⟩ := hM.sparsify_cost
  refine ⟨16 + 9 * Csp + 1, ?_⟩
  intro G U A0 k D B hpre hok
  have hFsets : ∀ A ∈ pdaF G U D B, A.card ≤ 3 := by
    intro A hA
    unfold pdaF at hA
    exact ((MGraph.Proved.family_form _ _ _) A hA).1
  have hc := hsp _ (pdaF G U D B) (pdaH k D B) (pdaJ k) hFsets
  have harg := pda_sparsify_arg_le G U A0 k D B hpre hok
  have hpos : (0 : ℝ) ≤ ((pdaF G U D B).card : ℝ) + ((pdaF G U D B).biUnion id).card
      + pdaH k D B + pdaJ k + 2 := by positivity
  have hw : (((pdaF G U D B).card : ℝ) + ((pdaF G U D B).biUnion id).card
      + pdaH k D B + pdaJ k + 2) ^ Csp ≤ pdaBnd (9 * Csp) G k := by
    refine le_trans (pow_le_pow_left₀ hpos harg Csp) ?_
    rw [← pow_mul]
    exact (pda_Bnd_basic G k (9 * Csp) (9 * Csp) le_rfl).2.2.1
  have hu : (2 : ℝ) ^ ((pdaH k D B : ℝ) / 2 ^ pdaJ k) ≤ pdaBnd 16 G k := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (pda_h_div_le G U A0 k D B hok)) ?_
    have := (pda_Bnd_basic G k 16 16 le_rfl).2.2.2
    push_cast at this
    exact this
  have hmul := pda_Bnd_mul G k 16 (9 * Csp) _ _ (by positivity) (by positivity) hu hw
  have hmono := (pda_Bnd_basic G k (16 + 9 * Csp) (16 + 9 * Csp + 1) (by omega)).1
  exact hc.trans (by convert hmul.trans hmono)

/-! ## The branch graph -/

/-- The kept families lie in the sparsifier's output (and so meet its
specification).
Proof: `unfold pdaKept`; `List.mem_filter`. -/
theorem pda_kept_sub (M : Model DelOps ℕ) (G : Graph) (U : Finset (Fin G.n)) (k : ℕ)
    (D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B) :
    F' ∈ pdaFams M G U k D B ∧ F'.card ≤ 6 ^ 8 * pdQ k ^ 16 * pdaH k D B := by
  unfold pdaKept at hF
  simpa using hF

-- proof of `pda_Qs_props` by claude-haiku (fallback, compile round 3)
/-- The renumbered `Q'` has sets of at most two vertices, and at most `n*` sets.
Proof: sets: `List.mem_map`, `Finset.mem_toList`, `pda_toLocal_card_le` and
`MGraph.Proved.family_Qp_card` (`hsub` from (S4) of `pda_fams_spec`,
`pda_kept_sub`). Count: `List.length_map`, `Finset.length_toList`,
`|Q'| ≤ |F'|` (`MGraph.Proved.family_kept_card`, with `pda_t_props` for its
hypotheses), `|F'| ≤ Δ h ≤ 6^8 q^{16} · 8kq ≤ n*` (`pda_kept_sub`,
`pda_H_le`, `unfold pdNStar`, `nlinarith`). -/
theorem pda_Qs_props (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B)
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B) :
    (∀ q ∈ pdaQs G U D B F', q.card ≤ 2) ∧ (pdaQs G U D B F').length ≤ pdMStar k (pdQ k) := by
  have hsub : ∀ A ∈ F', ∃ A₀ ∈ (pdaT G U D B).toM.family (pdaT G U D B).verts B, A ⊆ A₀ :=
    (pda_fams_spec M hM G U k D B).2.2.2.2 F' (pda_kept_sub M G U k D B F' hF).1
  obtain ⟨-, -, hBV, -, hpi, -⟩ := pda_t_props G U A0 k D B hok
  have hQ2 := MGraph.Proved.family_Qp_card (pdaT G U D B).toM (pdaT G U D B).verts B F' hsub
  have hk := MGraph.Proved.family_kept_card (pdaT G U D B).toM 1 (pdaT G U D B).verts B hBV hpi
    F' hsub
  have hFc := (pda_kept_sub M G U k D B F' hF).2
  have hH := pda_H_le G U A0 k D B hok
  have hq := pdt_pdQ_ge k
  constructor
  · intro q hq'
    unfold pdaQs at hq'
    obtain ⟨Q, hQm, rfl⟩ := List.mem_map.mp hq'
    exact (pda_toLocal_card_le _ _).trans (hQ2 Q (Finset.mem_toList.mp hQm))
  · have hlen : (pdaQs G U D B F').length = (MGraph.Qp B F').card := by
      unfold pdaQs
      exact (List.length_map _).trans (Finset.length_toList _)
    rw [hlen]
    unfold pdMStar
    have key : 6 ^ 8 * pdQ k ^ 16 * pdaH k D B ≤ 6 ^ 8 * pdQ k ^ 16 * (8 * k * pdQ k) :=
      Nat.mul_le_mul_left _ hH
    have hq1 : pdQ k ^ 17 ≤ pdQ k ^ 18 := pow_le_pow_right₀ (by omega) (by norm_num)
    have h2 : 6 ^ 8 * k * pdQ k ^ 17 ≤ 6 ^ 8 * k * pdQ k ^ 18 := Nat.mul_le_mul_left _ hq1
    nlinarith [h2, key, hFc, hk]

-- proof of `pda_JG_size_raw` by claude-haiku (fallback, compile round 3)
/-- The branch graph has at most `|B| + 19 q (kept components + kept core
edges)` vertices and edges.
Proof: `(pdaJG …).n + (pdaJG …).m = |V(G')| + |E(G'[V(G')])|` (`rfl`, unfold
`pdaJG pdaXV MGraph.toGraph`). `pda_vertsG'_card`, `pda_edgesG'_card`; each
kept component (`MGraph.keptComps` is a filter of `outComps`,
`Finset.mem_filter`) contributes `|T| + |E(T)| + |E(T, B)| ≤ 19 q`
(`pda_comp_size`), so `Finset.sum_add_distrib`, `Finset.sum_le_card_nsmul`;
a kept core edge contributes `1 ≤ 19 q`; `nlinarith`. -/
theorem pda_JG_size_raw (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B)
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :
    (pdaJG G U D B F').n + (pdaJG G U D B F').m ≤ B.card +
      (((pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F').card +
        ((pdaT G U D B).toM.keptCore B F').card) * (19 * pdQ k) := by
  have hn : (pdaJG G U D B F').n = (pdaXV G U D B F').card := rfl
  have hm : (pdaJG G U D B F').m =
      ((((pdaT G U D B).toM.G' (pdaT G U D B).verts B F')).edgesIn (pdaXV G U D B F')).card := rfl
  have hXV : pdaXV G U D B F' = (pdaT G U D B).toM.vertsG' (pdaT G U D B).verts B F' := rfl
  rw [hn, hm, hXV]
  have hV := pda_vertsG'_card (pdaT G U D B).toM (pdaT G U D B).verts B F'
  have hE := pda_edgesG'_card (pdaT G U D B).toM (pdaT G U D B).verts B F'
    ((pdaT G U D B).toM.vertsG' (pdaT G U D B).verts B F')
  have hmem : ∀ T ∈ (pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F',
      T ∈ (pdaT G U D B).toM.outComps (pdaT G U D B).verts B :=
    fun T hT => (Finset.mem_filter.mp hT).1
  have hS : ∑ T ∈ (pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F',
      (T.card + ((pdaT G U D B).toM.edgesIn T).card + ((pdaT G U D B).toM.edgesBetween T B).card)
        ≤ ((pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F').card * (19 * pdQ k) := by
    have := Finset.sum_le_card_nsmul _ _ (19 * pdQ k)
      (fun T hT => pda_comp_size G U A0 k D B hok T (hmem T hT))
    simpa [smul_eq_mul] using this
  have hsplit : ∑ T ∈ (pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F',
      (T.card + ((pdaT G U D B).toM.edgesIn T).card + ((pdaT G U D B).toM.edgesBetween T B).card)
        = ∑ T ∈ (pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F', T.card
          + ∑ T ∈ (pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F',
            (((pdaT G U D B).toM.edgesIn T).card + ((pdaT G U D B).toM.edgesBetween T B).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun T _ => by ring)
  have hq := pdt_pdQ_ge k
  have hcore : ((pdaT G U D B).toM.keptCore B F').card ≤
      ((pdaT G U D B).toM.keptCore B F').card * (19 * pdQ k) := by
    nlinarith [Nat.zero_le ((pdaT G U D B).toM.keptCore B F').card]
  have hid : (((pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F').card +
      ((pdaT G U D B).toM.keptCore B F').card) * (19 * pdQ k) =
      ((pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F').card * (19 * pdQ k) +
      ((pdaT G U D B).toM.keptCore B F').card * (19 * pdQ k) := by ring
  rw [hid]
  linarith [hV, hE, hS, hsplit, hcore]

-- proof of `pda_JG_size` by claude-haiku (fallback, compile round 1)
/-- The branch graph has at most `n* = 7kq + 152 · 6^8 k q^{18}` vertices
and edges.
Proof: `pda_JG_size_raw`; kept components plus kept core edges number at
most `|F'|` (`MGraph.Proved.family_kept_card`, hypotheses from `pda_t_props`
and (S4) of `pda_fams_spec` via `pda_kept_sub`); `|B| ≤ 7kq` (`hok`);
`|F'| ≤ 6^8 q^{16} h ≤ 6^8 q^{16} 8kq` (`pda_kept_sub`, `pda_H_le`).
So the total is at most `7kq + 19 q · 8 · 6^8 k q^{17}
= 7kq + 152 · 6^8 k q^{18}`; `unfold pdNStar`; `nlinarith`. -/
theorem pda_JG_size (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B)
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B) :
    (pdaJG G U D B F').n + (pdaJG G U D B F').m ≤ pdMStar k (pdQ k) := by
  have hraw := pda_JG_size_raw G U A0 k D B hok F'
  have hsub : ∀ A ∈ F', ∃ A₀ ∈ (pdaT G U D B).toM.family (pdaT G U D B).verts B, A ⊆ A₀ :=
    (pda_fams_spec M hM G U k D B).2.2.2.2 F' (pda_kept_sub M G U k D B F' hF).1
  obtain ⟨-, -, hBV, -, hpi, -⟩ := pda_t_props G U A0 k D B hok
  have hcount := MGraph.Proved.family_kept_card (pdaT G U D B).toM 1 (pdaT G U D B).verts B
    hBV hpi F' hsub
  have hFc := (pda_kept_sub M G U k D B F' hF).2
  have hH := Nat.mul_le_mul_left (6 ^ 8 * pdQ k ^ 16) (pda_H_le G U A0 k D B hok)
  have hkc : ((pdaT G U D B).toM.keptComps (pdaT G U D B).verts B F').card +
      ((pdaT G U D B).toM.keptCore B F').card ≤ 6 ^ 8 * pdQ k ^ 16 * (8 * k * pdQ k) := by
    linarith
  have hB : B.card ≤ 7 * k * pdQ k := hok.2.2.2.1
  have hmul := Nat.mul_le_mul_right (19 * pdQ k) hkc
  have hsimp : 6 ^ 8 * pdQ k ^ 16 * (8 * k * pdQ k) * (19 * pdQ k)
      = 152 * 6 ^ 8 * k * pdQ k ^ 18 := by ring
  unfold pdMStar
  linarith [hraw, hmul, hsimp, hB]

/-- The number of variables of a branch is `n*`: `pdVars J ≤ 3(n + m) ≤ 3m* ≤ n*`. -/
theorem pda_NN_bounds (M : Model DelOps ℕ) (hM : CoreAdmissible M)
    (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B)
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B) :
    pdNStar k (pdQ k) ≤ pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card)
        (pdNStar k (pdQ k)) ∧
      pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) ≤
        pdNStar k (pdQ k) := by
  unfold pdaNN
  refine ⟨le_max_left _ _, max_le le_rfl ?_⟩
  have h2 := pda_JG_size M hM G U A0 k D B hok F' hF
  unfold pdVars pdNStar
  omega

-- proof of `pda_N_poly` by claude-haiku (fallback, compile round 4)
/-- A number `N ≤ (Cv + 1) n* + Cv` is polynomial: `N + 2 ≤ P^c`.
Proof: `n* ≤ c₀ k q^{18}` (`pda_Nst_bounds`), `k + 1 ≤ P` (`pda_k_lt_n`),
`q ≤ k + 32 ≤ 32 P` (`pda_pdQ_le`); so `N + 2 ≤ c' P^{19}` with
`c' = (Cv + 1) c₀ 32^{18} + Cv + 2` (a natural number), and
`c' ≤ P^{c'}` (`pda_const_le_pow`); take `c = c' + 19`. -/
theorem pda_N_poly (Cv : ℕ) :
    ∃ c : ℕ, ∀ (G : Graph) (k N : ℕ), k + 1 ≤ G.size →
      N ≤ (Cv + 1) * pdNStar k (pdQ k) + Cv → (N : ℝ) + 2 ≤ ((G.size : ℝ) + 2) ^ c := by
  refine ⟨(Cv + 1) * (21 + 472 * 6 ^ 8) * 32 ^ 18 + Cv + 2 + 19, ?_⟩
  intro G k N hk2 hN
  have hkP : ((k : ℝ) + 1) ≤ (G.size : ℝ) := by exact_mod_cast hk2
  have hsz : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
  have hNst := pda_Nst_bounds k
  have hqN : (pdQ k : ℝ) ≤ (k : ℝ) + 32 := by exact_mod_cast pda_pdQ_le k
  have hNR : (N : ℝ) ≤ ((Cv : ℝ) + 1) * (pdNStar k (pdQ k) : ℝ) + Cv := by
    exact_mod_cast hN
  have hq0 : (0 : ℝ) ≤ (pdQ k : ℝ) := by positivity
  obtain ⟨P, hPe⟩ : ∃ P : ℝ, P = (G.size : ℝ) + 2 := ⟨_, rfl⟩
  rw [← hPe]
  have hP : (2 : ℝ) ≤ P := by linarith
  have hqP : (pdQ k : ℝ) ≤ 32 * P := by linarith
  have hkP2 : (k : ℝ) ≤ P := by linarith
  have hn : ((pdNStar k (pdQ k) : ℕ) : ℝ) ≤ (21 + 472 * 6 ^ 8) * 32 ^ 18 * P ^ 19 := by
    have hq26 : (pdQ k : ℝ) ^ 18 ≤ (32 * P) ^ 18 := pow_le_pow_left₀ hq0 hqP 18
    calc ((pdNStar k (pdQ k) : ℕ) : ℝ) ≤ (21 + 472 * 6 ^ 8 : ℝ) * k * (pdQ k : ℝ) ^ 18 :=
          hNst.1
      _ ≤ (21 + 472 * 6 ^ 8 : ℝ) * P * (32 * P) ^ 18 := by gcongr
      _ = (21 + 472 * 6 ^ 8) * 32 ^ 18 * P ^ 19 := by ring
  have hP27 : (1 : ℝ) ≤ P ^ 19 := one_le_pow₀ (by linarith)
  have hNs := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ (Cv : ℝ) + 1)
  have hA0 := pda_const_le_pow P hP ((Cv + 1) * (21 + 472 * 6 ^ 8) * 32 ^ 18 + Cv + 2)
  have hc : (((Cv + 1) * (21 + 472 * 6 ^ 8) * 32 ^ 18 + Cv + 2 : ℕ) : ℝ) =
      ((Cv : ℝ) + 1) * (21 + 472 * 6 ^ 8) * 32 ^ 18 + Cv + 2 := by
    push_cast
    ring
  rw [hc] at hA0
  have hmulA := mul_le_mul_of_nonneg_right hA0 (by positivity : (0 : ℝ) ≤ P ^ 19)
  have hprod := mul_nonneg (by positivity : (0 : ℝ) ≤ (Cv : ℝ) + 2) (sub_nonneg.mpr hP27)
  rw [pow_add]
  linarith [hmulA, hNs, hNR, hprod]

-- proof of `pda_N_exp` by claude-haiku (fallback, compile round 1)
/-- The exponent of the `sat` term: `Cs N / s(N) ≤ a x + Cs Cv` for
`n* ≤ N ≤ (Cv + 1) n* + Cv`.
Proof: take `a = Cs (Cv + 1) c₀ 32^{19}` with `c₀ = 21 + 472 · 6^8`.
`k ≤ n* ≤ N` (`pda_Nst_bounds`), so `s(N) ≥ s(k) ≥ 1` (`pda_sfun_mono`,
`pda_sfun_ge_one`) and `Cs N / s(N) ≤ Cs N / s(k)`
(`div_le_div_of_nonneg_left`). `N ≤ (Cv+1) c₀ k q^{18} + Cv`
(`pda_Nst_bounds`), `Cv / s(k) ≤ Cv`, and `k q^{18} / s(k) ≤ 32^{19} x`
(`pda_kq26_le`); `push_cast`; `nlinarith`/`gcongr`. -/
theorem pda_N_exp (Cs Cv : ℕ) :
    ∃ a : ℕ, ∀ (k N : ℕ),
      k ≤ N → N ≤ (Cv + 1) * pdNStar k (pdQ k) + Cv →
      (Cs : ℝ) * N / sfun N ≤ (a : ℝ) * pdaX k + Cs * Cv := by
  refine ⟨Cs * (Cv + 1) * (21 + 472 * 6 ^ 8) * 32 ^ 19, ?_⟩
  intro k N hkN hN
  have hx := pda_x_nonneg k
  have hs1 := pda_sfun_ge_one (k : ℝ) (Nat.cast_nonneg k)
  have hspos : (0 : ℝ) < sfun (k : ℝ) := by linarith
  have hsN : sfun (k : ℝ) ≤ sfun (N : ℝ) :=
    pda_sfun_mono (k : ℝ) (N : ℝ) (Nat.cast_nonneg k) (by exact_mod_cast hkN)
  have hNR : (N : ℝ) ≤ ((Cv : ℝ) + 1) * ((21 + 472 * 6 ^ 8 : ℝ) * ((k : ℝ) * (pdQ k : ℝ) ^ 18)) + Cv := by
    have h1 := mul_le_mul_of_nonneg_left (pda_Nst_bounds k).1
      (by positivity : (0 : ℝ) ≤ (Cv : ℝ) + 1)
    have h2 : (N : ℝ) ≤ ((Cv : ℝ) + 1) * ((pdNStar k (pdQ k) : ℕ) : ℝ) + Cv := by
      exact_mod_cast hN
    linarith
  have hA : (Cs : ℝ) * N / sfun (N : ℝ) ≤ (Cs : ℝ) * N / sfun (k : ℝ) := by
    gcongr
  have hCN : (Cs : ℝ) * N ≤ (Cs : ℝ) * (((Cv : ℝ) + 1) *
      ((21 + 472 * 6 ^ 8 : ℝ) * ((k : ℝ) * (pdQ k : ℝ) ^ 18)) + Cv) :=
    mul_le_mul_of_nonneg_left hNR (Nat.cast_nonneg _)
  have hB : (Cs : ℝ) * N / sfun (k : ℝ) ≤
      ((Cs : ℝ) * (((Cv : ℝ) + 1) * ((21 + 472 * 6 ^ 8 : ℝ) * ((k : ℝ) * (pdQ k : ℝ) ^ 18)) + Cv)) /
        sfun (k : ℝ) := by
    gcongr
  have hD := pda_kq26_le k
  have hE : (Cs : ℝ) * Cv / sfun (k : ℝ) ≤ (Cs : ℝ) * Cv :=
    div_le_self (by positivity) hs1
  have hF : ((Cs : ℝ) * (((Cv : ℝ) + 1) * ((21 + 472 * 6 ^ 8 : ℝ) * ((k : ℝ) * (pdQ k : ℝ) ^ 18)) + Cv)) /
      sfun (k : ℝ) = (Cs : ℝ) * ((Cv : ℝ) + 1) * (21 + 472 * 6 ^ 8) *
        ((k : ℝ) * (pdQ k : ℝ) ^ 18 / sfun (k : ℝ)) + (Cs : ℝ) * Cv / sfun (k : ℝ) := by
    ring
  have hG : (Cs : ℝ) * ((Cv : ℝ) + 1) * (21 + 472 * 6 ^ 8) *
      ((k : ℝ) * (pdQ k : ℝ) ^ 18 / sfun (k : ℝ)) ≤
      (Cs : ℝ) * ((Cv : ℝ) + 1) * (21 + 472 * 6 ^ 8) * (32 ^ 19 * pdaX k) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have ha : ((Cs * (Cv + 1) * (21 + 472 * 6 ^ 8) * 32 ^ 19 : ℕ) : ℝ) =
      (Cs : ℝ) * ((Cv : ℝ) + 1) * (21 + 472 * 6 ^ 8) * 32 ^ 19 := by
    push_cast
    ring
  rw [ha]
  linarith [hA, hB, hF, hG, hE]

-- proof of `pda_sat_term_bnd` by claude-haiku (fallback, compile round 1)
/-- The `sat` term `(N + 2)^{Cs} 2^{Cs N / s(N)}` for `n* ≤ N ≤ (Cv+1) n* + Cv`
is at most `2^{C x} P^C`.
Proof: `pda_N_poly Cv` gives `c`, `pda_N_exp Cs Cv` gives `a`; take
`C = c Cs + a + Cs Cv`. `(N + 2)^{Cs} ≤ P^{c Cs}` (`pow_le_pow_left₀`,
`pow_mul`); `2^{Cs N / s(N)} ≤ 2^{a x} · 2^{Cs Cv}`
(`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_add`) and
`2^{Cs Cv} ≤ P^{Cs Cv}` (`P ≥ 2`, `Real.rpow_natCast`, `pow_le_pow_left₀`);
then `pda_Bnd_mul`, `pda_Bnd_basic`. -/
theorem pda_sat_term_bnd (Cs Cv : ℕ) :
    ∃ C : ℕ, ∀ (G : Graph) (k N : ℕ), k + 1 ≤ G.size →
      k ≤ N → N ≤ (Cv + 1) * pdNStar k (pdQ k) + Cv →
      ((N : ℝ) + 2) ^ Cs * (2 : ℝ) ^ ((Cs : ℝ) * N / sfun N) ≤ pdaBnd C G k := by
  obtain ⟨c, hc⟩ := pda_N_poly Cv
  obtain ⟨a, ha⟩ := pda_N_exp Cs Cv
  refine ⟨c * Cs + (a + Cs * Cv), ?_⟩
  intro G k N hk2 hlo hN
  have hsz : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
  have hP2 : (2 : ℝ) ≤ (G.size : ℝ) + 2 := by linarith
  have hNP := hc G k N hk2 hN
  have hNpos : (0 : ℝ) ≤ (N : ℝ) + 2 := by positivity
  have hu : ((N : ℝ) + 2) ^ Cs ≤ pdaBnd (c * Cs) G k := by
    refine le_trans (pow_le_pow_left₀ hNpos hNP Cs) ?_
    rw [← pow_mul]
    exact (pda_Bnd_basic G k (c * Cs) (c * Cs) le_rfl).2.2.1
  have hw1 : (2 : ℝ) ^ ((Cs : ℝ) * N / sfun N) ≤
      (2 : ℝ) ^ ((a : ℝ) * pdaX k + (Cs : ℝ) * (Cv : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (ha k N hlo hN)
  have hsplit : (2 : ℝ) ^ ((a : ℝ) * pdaX k + (Cs : ℝ) * (Cv : ℝ)) =
      (2 : ℝ) ^ ((a : ℝ) * pdaX k) * (2 : ℝ) ^ ((Cs : ℝ) * (Cv : ℝ)) :=
    Real.rpow_add (by norm_num) _ _
  have h2a : (2 : ℝ) ^ ((a : ℝ) * pdaX k) ≤ pdaBnd a G k :=
    (pda_Bnd_basic G k a a le_rfl).2.2.2
  have hCC : (2 : ℝ) ^ ((Cs : ℝ) * (Cv : ℝ)) ≤ pdaBnd (Cs * Cv) G k := by
    have e : (Cs : ℝ) * (Cv : ℝ) = ((Cs * Cv : ℕ) : ℝ) := by norm_cast
    rw [e, Real.rpow_natCast]
    exact le_trans (pow_le_pow_left₀ (by norm_num) hP2 _)
      (pda_Bnd_basic G k (Cs * Cv) (Cs * Cv) le_rfl).2.2.1
  have hw : (2 : ℝ) ^ ((Cs : ℝ) * N / sfun N) ≤ pdaBnd (a + Cs * Cv) G k :=
    hw1.trans (hsplit.le.trans (pda_Bnd_mul G k a (Cs * Cv) _ _ (by positivity)
      (by positivity) h2a hCC))
  exact pda_Bnd_mul G k (c * Cs) (a + Cs * Cv) _ _ (by positivity) (by positivity) hu hw

/-- The padded constraints of a kept branch, plus the self-reduction's unit
clauses, have at most `12N + 12` literal occurrences. -/
theorem pda_psi_occ (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B)
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B) :
    (pdaPsi (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k))).occ +
        (pdaJG G U D B F').n ≤
      12 * pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) + 12 := by
  obtain ⟨hq2, hlen⟩ := pda_Qs_props M hM G U A0 k D B hok F' hF
  obtain ⟨-, hJn, hNst, -, hocc⟩ :=
    pda_psi_wf (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) hq2
  have hJG := pda_JG_size M hM G U A0 k D B hok F' hF
  have hmn : pdMStar k (pdQ k) ≤ pdNStar k (pdQ k) := by unfold pdNStar; omega
  omega

/-- A kept branch costs at most `2 P^{Cst} + ((k+1) N + 1) (N+2)^{Cs} 2^{Cs N/s(N)}`
where `N = pdaNN …` and `Cst`, `Cs` are the constants of `step_cost` and of
the `count` cost (`hsat`). -/
theorem pda_br_time_raw (M : Model DelOps ℕ) (hM : CoreAdmissible M) (Cst Cs : ℕ)
    (hst : ∀ G : Graph, (M.cost (DelOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cst)
    (hsat : ∀ (N : ℕ) (Γ : Constraints) (n : ℕ), Γ.VarsLt N → Γ.occ ≤ 12 * N + 12 →
      Γ.cls.length + Γ.amo.length ≤ 12 * N + 12 → n ≤ N →
      (M.cost (DelOps.count N Γ (dForm n)) : ℝ) ≤
        ((N : ℝ) + 2) ^ Cs * (2 : ℝ) ^ ((Cs : ℝ) * N / sfun N))
    {T : ℕ} (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
    (D B : Finset (Fin G.n)) (hok : pdaTupleOK G U A0 k D B)
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B) :
    (((pdaBr G U k D B F').time (withTape M ρ) : ℕ) : ℝ) ≤
      2 * ((G.size : ℝ) + 2) ^ Cst +
        (((k : ℝ) + 1) *
          (pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) : ℝ) + 1) *
        (((pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) : ℝ) + 2) ^ Cs *
          (2 : ℝ) ^ ((Cs : ℝ) *
            (pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) : ℝ) /
            sfun (pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card)
              (pdNStar k (pdQ k)) : ℝ))) := by
  have hQ := (pda_Qs_props M hM G U A0 k D B hok F' hF).1
  have hwf := pda_psi_wf (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) hQ
  have hocc := pda_psi_occ M hM G U A0 k D B hok F' hF
  have hlen : (pdaPsi (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k))).cls.length +
      (pdaPsi (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k))).amo.length +
        (pdaJG G U D B F').n ≤
      12 * pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) + 12 := by
    have h1 := pda_psi_len (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k))
    obtain ⟨hq2, hlq⟩ := pda_Qs_props M hM G U A0 k D B hok F' hF
    have hJG := pda_JG_size M hM G U A0 k D B hok F' hF
    have hmn : pdMStar k (pdQ k) ≤ pdNStar k (pdQ k) := by unfold pdNStar; omega
    have hNs := hwf.2.2.1
    have hJn' := hwf.2.1
    omega
  set NN := pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k)) with hNN
  have hBs : (0 : ℝ) ≤ ((NN : ℝ) + 2) ^ Cs * (2 : ℝ) ^ ((Cs : ℝ) * (NN : ℝ) / sfun (NN : ℝ)) := by
    positivity
  have key := pda_pdBranch_time_le M ρ G U D k (k - D.card) (pdNStar k (pdQ k)) (pdaJG G U D B F')
    (pdaQs G U D B F') (fromLocal (pdaXV G U D B F')) hQ (((G.size : ℝ) + 2) ^ Cst) _ hBs (hst G)
    (fun Γ' hV hO hL => hsat _ Γ' _ hV (le_trans hO hocc) (le_trans hL hlen) hwf.2.1)
  have hJn : ((pdaJG G U D B F').n : ℝ) ≤ (NN : ℝ) := by exact_mod_cast hwf.2.1
  have hl : ((k - D.card : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hc : (((k - D.card : ℕ) : ℝ) + 1) * ((pdaJG G U D B F').n : ℝ) + 1 ≤
      ((k : ℝ) + 1) * (NN : ℝ) + 1 := by
    have := mul_le_mul (by linarith : ((k - D.card : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1) hJn
      (by positivity) (by positivity)
    linarith
  have hfin := mul_le_mul_of_nonneg_right hc hBs
  rw [pda_br_eq]
  push_cast at key
  linarith [key, hfin]

/-- A kept branch costs at most `2^{C x} P^C`. -/
theorem pda_br_bnd (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
      (D B : Finset (Fin G.n))
      (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))),
      CompPre PiPD G U A0 k → pdaTupleOK G U A0 k D B → F' ∈ pdaKept M G U k D B →
      (((pdaBr G U k D B F').time (withTape M ρ) : ℕ) : ℝ) ≤ pdaBnd C G k := by
  obtain ⟨Cst, hst⟩ := hM.step_cost
  obtain ⟨C0, hcnt⟩ := hM.count_cost 1 12
  have hsat0 : ∀ (N : ℕ) (Γ : Constraints) (n : ℕ), Γ.VarsLt N → Γ.occ ≤ 12 * N + 12 →
      Γ.cls.length + Γ.amo.length ≤ 12 * N + 12 → n ≤ N →
      (M.cost (DelOps.count N Γ (dForm n)) : ℝ) ≤
        ((N : ℝ) + 2) ^ (2 * C0) * (2 : ℝ) ^ (((2 * C0 : ℕ) : ℝ) * N / sfun N) := by
    intro N Γ n hV hO hL hn
    have hco : CoeffLe (dForm n) 1 := by
      intro a ha x hx
      simp only [dForm, List.mem_singleton] at ha
      subst ha
      simp only [List.mem_replicate] at hx
      omega
    have h := hcnt N Γ (dForm n) 1 hV hO hL (by simp [dForm])
      (by intro a ha; simp only [dForm, List.mem_singleton] at ha; subst ha; simpa using hn) hco
    have hN2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by have := (Nat.cast_nonneg N : (0:ℝ) ≤ N); linarith
    have hsN : 0 < sfun (N : ℝ) := by
      have := pda_sfun_ge_one (N : ℝ) (Nat.cast_nonneg N); linarith
    have hp : (((N : ℝ) + 2) * ((1 : ℕ) + 1)) ^ C0 ≤ ((N : ℝ) + 2) ^ (2 * C0) := by
      rw [pow_mul, show ((N : ℝ) + 2) ^ 2 = ((N : ℝ) + 2) * ((N : ℝ) + 2) by ring]
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      nlinarith
    have he : (2 : ℝ) ^ ((C0 : ℝ) * N / sfun N) ≤ (2 : ℝ) ^ (((2 * C0 : ℕ) : ℝ) * N / sfun N) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      apply div_le_div_of_nonneg_right _ hsN.le
      nlinarith [(Nat.cast_nonneg C0 : (0:ℝ) ≤ C0), (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    exact h.trans (mul_le_mul hp he (by positivity) (by positivity))
  obtain ⟨C1, hC1⟩ := pda_sat_term_bnd (2 * C0) 0
  obtain ⟨c, hc⟩ := pda_N_poly 0
  refine ⟨(Cst + 1) + ((c + 1) + C1) + 1, ?_⟩
  intro T ρ G U A0 k D B F' hpre hok hF
  have hbr := pda_br_time_raw M hM Cst (2 * C0) hst hsat0 ρ G U A0 k D B hok F' hF
  obtain ⟨hlo, hhi⟩ := pda_NN_bounds M hM G U A0 k D B hok F' hF
  set NN := pdaNN (pdaJG G U D B F') (pdaQs G U D B F') (k - D.card) (pdNStar k (pdQ k))
    with hNNdef
  have hhi' : NN ≤ (0 + 1) * pdNStar k (pdQ k) + 0 := by omega
  have hNP := hc G k NN (pda_k_lt_n G U A0 k hpre).2 hhi'
  have hsat_b := hC1 G k NN (pda_k_lt_n G U A0 k hpre).2 ((pda_Nst_bounds k).2.trans hlo) hhi'
  have hk := (pda_k_lt_n G U A0 k hpre).2
  have hkP : (k : ℝ) + 1 ≤ (G.size : ℝ) + 2 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (G.size : ℝ) := by exact_mod_cast hk
    push_cast at this; linarith
  have hPc := (pda_Bnd_basic G k (c + 1) (c + 1) le_rfl).2.2.1
  have hNN1 : ((k : ℝ) + 1) * (NN : ℝ) + 1 ≤ pdaBnd (c + 1) G k := by
    have h1 : ((k : ℝ) + 1) * (NN : ℝ) + 1 ≤ ((G.size : ℝ) + 2) * ((NN : ℝ) + 2) := by
      nlinarith [(Nat.cast_nonneg NN : (0:ℝ) ≤ NN)]
    have h2 : ((G.size : ℝ) + 2) * ((NN : ℝ) + 2) ≤ ((G.size : ℝ) + 2) * ((G.size : ℝ) + 2) ^ c :=
      mul_le_mul_of_nonneg_left hNP (by positivity)
    rw [pow_succ] at hPc
    linarith [mul_comm ((G.size : ℝ) + 2) (((G.size : ℝ) + 2) ^ c)]
  have hprod := pda_Bnd_mul G k (c + 1) C1 _ _ (by positivity) (by positivity) hNN1 hsat_b
  have hP2 : (2 : ℝ) ≤ (G.size : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
    linarith
  have hPpos : (0 : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cst := by positivity
  have hPw : 2 * ((G.size : ℝ) + 2) ^ Cst ≤ pdaBnd (Cst + 1) G k := by
    refine le_trans ?_ (pda_Bnd_basic G k (Cst + 1) (Cst + 1) le_rfl).2.2.1
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hP2 hPpos]
  have hsum := pda_Bnd_add G k (Cst + 1) ((c + 1) + C1) _ _ hPw hprod
  push_cast at hbr hsum
  exact hbr.trans hsum

/-- A tuple returned by the trial meets `pdaTupleOK`.
Proof: `(Proved.pd_trial M G U A0 k pre hpre).1 T ρ`; rewrite with `h`. -/
theorem pda_tuple_ok (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ) (hpre : CompPre PiPD G U A0 k)
    (D B : Finset (Fin G.n))
    (h : (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval (withTape M ρ) =
      .tuple D B) :
    pdaTupleOK G U A0 k D B := by
  have := (Proved.pd_trial M G U A0 k pre hpre).1 T ρ
  rw [h] at this
  exact this

-- proof of `pda_trial_bnd` by claude-haiku (fallback, compile round 2)
/-- One trial costs at most `2^{C x} P^C`.
Proof: constants from `pda_struct_bnd`, `pda_sparsify_bnd`, `pda_br_bnd` and
`hM.step_cost`. `pda_oneTrial_time`; split on the trial's result. `fail`,
`sol`: only the structural trial. `tuple D B` (`pda_tuple_ok`): step +
sparsify + `firstSome` over the kept families, which costs at most
`|kept| · pdaBnd C_br` (`pda_firstSome_time_le`), with
`|kept| ≤ pdaBnd 16` (`pda_kept_len_bnd`); combine with `pda_Bnd_add`,
`pda_Bnd_mul`, `pda_Bnd_basic` (monotonicity to one `C`). -/
theorem pda_trial_bnd (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ),
      CompPre PiPD G U A0 k →
      (((pdOneTrial G U A0 k pre).time (withTape M ρ) : ℕ) : ℝ) ≤ pdaBnd C G k := by
  obtain ⟨C1, hstruct⟩ := pda_struct_bnd M hM
  obtain ⟨C2, hbrb⟩ := pda_br_bnd M hM
  obtain ⟨C3, hspb⟩ := pda_sparsify_bnd M hM
  obtain ⟨Cst, hst⟩ := hM.step_cost
  refine ⟨C1 + (Cst + (C3 + (16 + C2) + 1) + 1) + 1, ?_⟩
  intro T ρ G U A0 k pre hpre
  have hS := hstruct T ρ G U A0 k pre hpre
  have h0 : 0 ≤ pdaBnd C2 G k := le_trans zero_le_one (pda_Bnd_basic G k C2 C2 le_rfl).2.1
  have hstep : ((M.cost (DelOps.step G) : ℕ) : ℝ) ≤ pdaBnd Cst G k :=
    le_trans (hst G) (pda_Bnd_basic G k Cst Cst le_rfl).2.2.1
  rw [pda_oneTrial_time]
  generalize hres : (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
    (withTape M ρ) = r
  cases r with
  | fail =>
    dsimp only
    have hmono := (pda_Bnd_basic G k C1 (C1 + (Cst + (C3 + (16 + C2) + 1) + 1) + 1) (by omega)).1
    push_cast
    linarith
  | sol D =>
    dsimp only
    have hmono := (pda_Bnd_basic G k C1 (C1 + (Cst + (C3 + (16 + C2) + 1) + 1) + 1) (by omega)).1
    push_cast
    linarith
  | tuple D B =>
    dsimp only
    have hok := pda_tuple_ok M ρ G U A0 k pre hpre D B hres
    have hsp := hspb G U A0 k D B hpre hok
    have hfs : (((firstSome (pdaKept M G U k D B) (pdaBr G U k D B)).time (withTape M ρ) : ℕ) : ℝ)
        ≤ pdaBnd (16 + C2) G k :=
      le_trans (pda_firstSome_time_le (withTape M ρ) (pdaKept M G U k D B) (pdaBr G U k D B)
        (pdaBnd C2 G k) h0 (fun F' hF' => hbrb T ρ G U A0 k D B F' hpre hok hF'))
        (pda_Bnd_mul G k 16 C2 _ _ (Nat.cast_nonneg _) h0
          (pda_kept_len_bnd M hM G U A0 k D B hok) le_rfl)
    have hsum1 := pda_Bnd_add G k C3 (16 + C2) _ _ hsp hfs
    have hsum2 := pda_Bnd_add G k Cst (C3 + (16 + C2) + 1) _ _ hstep hsum1
    have hsum3 := pda_Bnd_add G k C1 (Cst + (C3 + (16 + C2) + 1) + 1) _ _ hS hsum2
    push_cast
    linarith [hsum3]

-- proof of `pda_trials_bnd` by claude-haiku (fallback, compile round 2)
/-- The number of trials is at most `2^{24 x} P^{24}`.
Proof: `unfold pdTrials`; `Nat.ceil_lt_add_one` (the argument is `≥ 0`):
`τ ≤ e^{6k/q} log(3n) + 1`. `e^{6k/q} ≤ 2^{12k/q} ≤ 2^{24 x}`
(`pda_exp_le_two_rpow`, `pda_kq_le`, `Real.rpow_le_rpow_of_exponent_le`);
`log(3n) ≤ 3n ≤ 3P` (`Real.log_le_sub_one_of_pos`); `3P + 1 ≤ P^{24}`
(`P ≥ 3`, `pda_k_lt_n`); `pda_Bnd_basic`. -/
theorem pda_trials_bnd (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ)
    (hpre : CompPre PiPD G U A0 k) : (pdTrials G.n k : ℝ) ≤ pdaBnd 24 G k := by
  have hk := pda_k_lt_n G U A0 k hpre
  have hn1 : (1 : ℝ) ≤ (G.n : ℝ) := by
    have : 1 ≤ G.n := by omega
    exact_mod_cast this
  have hL0 : 0 ≤ Real.log (3 * (G.n : ℝ)) := Real.log_nonneg (by linarith)
  have hE0 : 0 ≤ Real.exp (6 * (k : ℝ) / pdQ k) := (Real.exp_pos _).le
  have hx0 : 0 ≤ Real.exp (6 * (k : ℝ) / pdQ k) * Real.log (3 * (G.n : ℝ)) :=
    mul_nonneg hE0 hL0
  have hceil : ((pdTrials G.n k : ℕ) : ℝ) < Real.exp (6 * (k : ℝ) / pdQ k) *
      Real.log (3 * (G.n : ℝ)) + 1 := by
    unfold pdTrials
    exact Nat.ceil_lt_add_one hx0
  have hE : Real.exp (6 * (k : ℝ) / pdQ k) ≤ (2 : ℝ) ^ (24 * pdaX k) := by
    have h1 := pda_exp_le_two_rpow (6 * (k : ℝ) / pdQ k) (by positivity)
    have h2 := pda_kq_le k
    have e : 2 * (6 * (k : ℝ) / pdQ k) = 12 * ((k : ℝ) / pdQ k) := by ring
    have h3 : (2 : ℝ) ^ (2 * (6 * (k : ℝ) / pdQ k)) ≤ (2 : ℝ) ^ (24 * pdaX k) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact h1.trans h3
  have hns : (G.n : ℝ) ≤ (G.size : ℝ) := by
    unfold Graph.size
    exact_mod_cast Nat.le_add_right _ _
  have hL : Real.log (3 * (G.n : ℝ)) ≤ 3 * (G.size : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 3 * (G.n : ℝ))
    linarith
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (24 * pdaX k) := by positivity
  have hprod := mul_le_mul hE hL hL0 hX0
  have hX1 : (1 : ℝ) ≤ (2 : ℝ) ^ (24 * pdaX k) :=
    Real.one_le_rpow (by norm_num) (by linarith [pda_x_nonneg k])
  have hP2 : (2 : ℝ) ≤ (G.size : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
    linarith
  have h23 : (2 : ℝ) ^ 23 ≤ ((G.size : ℝ) + 2) ^ 23 := pow_le_pow_left₀ (by norm_num) hP2 23
  have h23' : (2 : ℝ) ^ 23 = 8388608 := by norm_num
  rw [h23'] at h23
  have hPpoly : 3 * (G.size : ℝ) + 1 ≤ ((G.size : ℝ) + 2) ^ 24 := by
    have e : ((G.size : ℝ) + 2) ^ 24 = ((G.size : ℝ) + 2) ^ 23 * ((G.size : ℝ) + 2) := by ring
    have h2 : 8388608 * ((G.size : ℝ) + 2) ≤ ((G.size : ℝ) + 2) ^ 23 * ((G.size : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right h23 (by linarith)
    linarith
  have hfin : (2 : ℝ) ^ (24 * pdaX k) * (3 * (G.size : ℝ)) + 1 ≤
      (2 : ℝ) ^ (24 * pdaX k) * ((G.size : ℝ) + 2) ^ 24 := by
    linarith [mul_le_mul_of_nonneg_left hPpoly hX0, hX1]
  have hB : pdaBnd 24 G k = (2 : ℝ) ^ (24 * pdaX k) * ((G.size : ℝ) + 2) ^ 24 := by
    unfold pdaBnd
    norm_num
  rw [hB]
  linarith [hceil, hprod, hfin]

/-- The compression step costs at most `2^{C x} P^C`.
Proof: `pda_trial_bnd` gives `C₀`; take `C = 24 + C₀`. `pda_compress_eq`,
`pda_firstSome_time_le` with `B = pdaBnd C₀` (each trial is a `CompPre`
call), `List.length_range`, `pda_trials_bnd`, `pda_Bnd_mul`. -/
theorem pda_compress_time (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre PiPD G U A0 k →
      (((pdCompress G U A0 k r).time (withTape M ρ) : ℕ) : ℝ) ≤ pdaBnd C G k := by
  obtain ⟨C₀, hC₀⟩ := pda_trial_bnd M hM
  refine ⟨24 + C₀, fun T ρ G U A0 k r hpre => ?_⟩
  rw [pda_compress_eq]
  have h0 : 0 ≤ pdaBnd C₀ G k := le_trans zero_le_one (pda_Bnd_basic G k C₀ C₀ le_rfl).2.1
  refine le_trans (pda_firstSome_time_le _ _ _ (pdaBnd C₀ G k) h0
    (fun t _ => hC₀ T ρ G U A0 k [r, t] hpre)) ?_
  rw [List.length_range]
  exact pda_Bnd_mul G k 24 C₀ _ _ (Nat.cast_nonneg _) h0 (pda_trials_bnd G U A0 k hpre) le_rfl

/-! ## Soundness -/

/-- A branch of a trial returns only verified solutions.
Proof: `pda_br_eq`; `pda_pdBranch_sound`. -/
theorem pda_br_sound (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (S : Finset (Fin G.n)) (h : (pdaBr G U k D B F').eval (withTape M ρ) = some S) :
    IsSolOn PiPD G U S k := by
  rw [pda_br_eq] at h
  exact pda_pdBranch_sound M ρ G U D k _ _ _ _ _ S h

/-- One trial returns only solutions.
Proof: `pda_oneTrial_eval`; split on the structural trial's result. `sol D`:
`(Proved.pd_trial …).1 T ρ` gives `D ⊆ A₀ ⊆ U` (`hpre.1`), `|D| ≤ k`,
`PiPD`. `tuple`: `pda_firstSome_eval_some` and `pda_br_sound`. `fail`:
`none ≠ some`. -/
theorem pda_oneTrial_sound (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ) (hpre : CompPre PiPD G U A0 k)
    (S : Finset (Fin G.n)) (h : (pdOneTrial G U A0 k pre).eval (withTape M ρ) = some S) :
    IsSolOn PiPD G U S k := by
  rw [pda_oneTrial_eval] at h
  have hs := (Proved.pd_trial M G U A0 k pre hpre).1 T ρ
  revert h hs
  cases (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval (withTape M ρ) with
  | fail => intro h; simp at h
  | sol D =>
    intro h hs
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hs.1.trans hpre.1, hs.2.1, hs.2.2⟩
  | tuple D B =>
    intro h _
    obtain ⟨F', -, hF'⟩ := pda_firstSome_eval_some _ _ _ S h
    exact pda_br_sound M ρ G U k D B F' S hF'

/-- The compression step returns only solutions.
Proof: `pda_compress_eq`, `pda_firstSome_eval_some`, `pda_oneTrial_sound`. -/
theorem pda_compress_sound (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k r : ℕ) (hpre : CompPre PiPD G U A0 k)
    (S : Finset (Fin G.n)) (h : (pdCompress G U A0 k r).eval (withTape M ρ) = some S) :
    IsSolOn PiPD G U S k := by
  rw [pda_compress_eq] at h
  obtain ⟨t, -, ht⟩ := pda_firstSome_eval_some _ _ _ S h
  exact pda_oneTrial_sound M ρ G U A0 k [r, t] hpre S ht

/-! ## Locality -/

/-- A branch of a trial does not read the tape.
Proof: `pda_br_eq`; `pda_pdBranch_tape`. -/
theorem pda_br_tape (M : Model DelOps ℕ) {T : ℕ} (ρ ρ' : Tape T) (G : Graph)
    (U : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}))) :
    (pdaBr G U k D B F').eval (withTape M ρ) = (pdaBr G U k D B F').eval (withTape M ρ') := by
  rw [pda_br_eq]
  exact pda_pdBranch_tape M ρ ρ' G U D k _ _ _ _ _

/-- Trial `t` of round `r` reads only the addresses `addr (r :: t :: _)`.
Proof: `pda_oneTrial_eval` on both sides. The structural trial is
`trialLoop … (k + 2) ∅` (`rfl`); `rtr_loop_local` with `pre = [r, t]`
(`[r, t] ++ [j, b] = r :: t :: [j, b]`, `rfl`) makes the results equal;
rewrite, split on the result; for `tuple`, `pda_firstSome_eval_congr` with
`pda_br_tape`. -/
theorem pda_oneTrial_local (M : Model DelOps ℕ) {T : ℕ} (ρ ρ' : Tape T) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k r t : ℕ)
    (h : ∀ (l : List ℕ) (n : ℕ),
      readTape ρ (addr (r :: t :: l)) n = readTape ρ' (addr (r :: t :: l)) n) :
    (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) =
      (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ') := by
  have hst : (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) [r, t]).eval
      (withTape M ρ) =
      (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) [r, t]).eval (withTape M ρ') :=
    rtr_loop_local M G U A0 k (pdQ k) 1 0 _ [r, t] (k + 2) ∅ ρ ρ'
      (fun j _ b n => h [j, b] n)
  rw [pda_oneTrial_eval, pda_oneTrial_eval, ← hst]
  cases (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) [r, t]).eval
      (withTape M ρ) with
  | fail => rfl
  | sol D => rfl
  | tuple D B =>
    exact pda_firstSome_eval_congr _ _ _ _ (fun F' _ => pda_br_tape M ρ ρ' G U k D B F')

/-- The compression step of round `r` reads only `addr (r :: _)`.
Proof: `pda_compress_eq`; `pda_firstSome_eval_congr`; `pda_oneTrial_local`
with `l ↦ t :: l`. -/
theorem pda_compress_local (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k r T : ℕ) (ρ ρ' : Tape T)
    (h : ∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) :
    (pdCompress G U A0 k r).eval (withTape M ρ) = (pdCompress G U A0 k r).eval (withTape M ρ') := by
  rw [pda_compress_eq]
  exact pda_firstSome_eval_congr _ _ _ _
    (fun t _ => pda_oneTrial_local M ρ ρ' G U A0 k r t (fun l n => h (t :: l) n))

/-! ## Completeness of one trial -/

-- proof of `pda_project` by claude-haiku (fallback, compile round 1)
/-- A solution `S₀ ⊇ D` of `G[U]` gives a solution `Ŝ` of `Ĥ` with
`|Ŝ| ≤ k - |D|`.
Proof: `ShortState.Proved.shortening_project` with `r = 1`, `S = S₀ \ D`, the
facts of `pda_t_props`. Its hypothesis `H - S ∈ Π_1`: the live vertices of the
initial state are `U \ D`, `(U \ D) \ (S₀ \ D) = U \ S₀` (as `D ⊆ S₀`,
`ext`, `simp`, `tauto`), `ShortState.Proved.ofSet_inPi` and `hS0` (`PiPD`).
`|S₀ \ D| = |S₀| - |D| ≤ k - |D|` (`card_sdiff`). -/
theorem pda_project (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) (S0 : Finset (Fin G.n)) (hS0U : S0 ⊆ U)
    (hS0k : S0.card ≤ k) (hS0 : PiPD G (U \ S0)) (hDS : D ⊆ S0) :
    ∃ Shat ⊆ (pdaT G U D B).verts, Shat.card ≤ k - D.card ∧
      (pdaT G U D B).toM.InPi 1 ((pdaT G U D B).verts \ Shat) := by
  obtain ⟨-, -, -, -, -, hst, hpi0⟩ := pda_t_props G U A0 k D B hok
  have hwf0 : (ShortState.ofSet G.toM (U \ D)).WF := ShortState.Proved.ofSet_wf G.toM (U \ D)
  have hv0 : (ShortState.ofSet G.toM (U \ D)).verts = U \ D := rfl
  have hBs : B ⊆ (ShortState.ofSet G.toM (U \ D)).verts := by
    rw [hv0]
    exact hok.2.2.1
  have hset : (U \ D) \ (S0 \ D) = U \ S0 := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxU, hxD⟩, hx⟩
      exact ⟨hxU, fun hS => hx ⟨hS, hxD⟩⟩
    · rintro ⟨hxU, hxS⟩
      exact ⟨⟨hxU, fun hxD => hxS (hDS hxD)⟩, fun h => hxS h.1⟩
  have hpiS : (ShortState.ofSet G.toM (U \ D)).toM.InPi 1
      ((ShortState.ofSet G.toM (U \ D)).verts \ (S0 \ D)) := by
    rw [hv0]
    refine (ShortState.Proved.ofSet_inPi G.toM (U \ D) 1 Finset.sdiff_subset).mpr ?_
    rw [hset]
    exact hS0
  obtain ⟨Shat, hsub, hcard, himp, -⟩ :=
    ShortState.Proved.shortening_project 1 B hwf0 hBs hpi0 hst (S0 \ D)
  have hc2 := Finset.card_sdiff_add_card_eq_card hDS
  exact ⟨Shat, hsub, by omega, himp hpiS⟩

-- proof of `pda_exists_kept` by claude-haiku (fallback, compile round 2)
/-- `X_Ŝ` hits a kept family.
Proof: `X_Ŝ` hits `F(Ĥ, B)` (`MGraph.Proved.family_hits`, `pda_t_props`) and
`|X_Ŝ| ≤ |Ŝ| + |B \ Ŝ| ≤ (k - |D|) + |B| = h`
(`MGraph.Proved.family_card_pi` with `r = 1`, `card_sdiff_le`/`card_le_card`).
(S2) of `pda_fams_spec` gives `F' ∈ pdaFams` hit by `X_Ŝ` (`HitsAll` and
`MGraph.Hits` are the same, `Iff.rfl`). By (S1) every symbol is in at most
`6^8 2^{8 j} = 6^8 q^{16}` sets (`pda_freq_eq`), so
`|F'| ≤ |X_Ŝ| · 6^8 q^{16} ≤ 6^8 q^{16} h` (`pda_hits_card_le`), and
`F' ∈ pdaKept` (`List.mem_filter`). -/
theorem pda_exists_kept (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) (Shat : Finset (Fin G.n))
    (hSt : Shat ⊆ (pdaT G U D B).verts) (hSk : Shat.card ≤ k - D.card)
    (hSpi : (pdaT G U D B).toM.InPi 1 ((pdaT G U D B).verts \ Shat)) :
    ∃ F' ∈ pdaKept M G U k D B,
      MGraph.Hits ((pdaT G U D B).toM.XS (pdaT G U D B).verts B Shat) F' := by
  obtain ⟨-, -, hBV, -, hpiB, -, -⟩ := pda_t_props G U A0 k D B hok
  have hfam := MGraph.Proved.family_hits (pdaT G U D B).toM 1 (pdaT G U D B).verts B hBV hpiB Shat
  have hcardX := MGraph.Proved.family_card_pi (pdaT G U D B).toM 1 le_rfl (pdaT G U D B).verts B
    hBV hpiB Shat hSpi
  have hBS : (B \ Shat).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
  have hXcard : ((pdaT G U D B).toM.XS (pdaT G U D B).verts B Shat).card ≤ pdaH k D B := by
    unfold pdaH
    omega
  have hspec := pda_fams_spec M hM G U k D B
  obtain ⟨F', hF'mem, hF'hit⟩ := hspec.2.2.1 _ hXcard hfam
  have hcardF : F'.card ≤ 6 ^ 8 * pdQ k ^ 16 * pdaH k D B := by
    have hc : ∀ x, (F'.filter (fun A => x ∈ A)).card ≤ 6 ^ 8 * pdQ k ^ 16 := by
      intro x
      have hx := ((hspec.2.1 F' hF'mem).2 x).trans (pda_freq_eq k).le
      convert hx
    have h1 := pda_hits_card_le F' _ (6 ^ 8 * pdQ k ^ 16) hF'hit hc
    have h2 := Nat.mul_le_mul_right (6 ^ 8 * pdQ k ^ 16) hXcard
    calc F'.card ≤ _ := h1
      _ ≤ pdaH k D B * (6 ^ 8 * pdQ k ^ 16) := h2
      _ = 6 ^ 8 * pdQ k ^ 16 * pdaH k D B := by ring
  refine ⟨F', ?_, hF'hit⟩
  unfold pdaKept
  exact List.mem_filter.mpr ⟨hF'mem, decide_eq_true hcardF⟩

-- proof of `pda_branch_local_good` by claude-haiku (fallback, compile round 1)
/-- The branch of a kept family hit by `X_Ŝ` has a local solution.
Proof: `MGraph.Proved.family_restrict` (with `r = 1`, `S = Ŝ`, `hsub` from
(S4) of `pda_fams_spec` and `pda_kept_sub`) gives, for `S' = Ŝ ∩ V(G')`,
`G'[V(G') \ S'] ∈ Π_1` and `S'` meets every set of `Q'`. Take
`S = toLocal (pdaXV …) S'`: `|S| = |S'| ≤ |Ŝ| ≤ k - |D|` (`pda_toLocal_card`,
`card_le_card inter_subset_left`); it meets every set of `pdaQs`
(`List.mem_map`, `Finset.mem_toList`, `pda_toLocal_meets`,
`pda_fromLocal_toLocal`); and `J - S ∈ Π_1` by `pda_toGraph_inPi` and
`pda_fromLocal_toLocal` (`unfold pdaJG pdaXV`). -/
theorem pda_branch_local_good (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) (Shat : Finset (Fin G.n))
    (hSt : Shat ⊆ (pdaT G U D B).verts) (hSk : Shat.card ≤ k - D.card)
    (hSpi : (pdaT G U D B).toM.InPi 1 ((pdaT G U D B).verts \ Shat))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B)
    (hhit : MGraph.Hits ((pdaT G U D B).toM.XS (pdaT G U D B).verts B Shat) F') :
    ∃ S : Finset (Fin (pdaJG G U D B F').n), S.card ≤ k - D.card ∧
      (∀ q ∈ pdaQs G U D B F', ∃ v ∈ q, v ∈ S) ∧ (pdaJG G U D B F').toM.InPi 1 (univ \ S) := by
  obtain ⟨-, -, hBV, -, hpiB, -, -⟩ := pda_t_props G U A0 k D B hok
  have hsub : ∀ A ∈ F', ∃ A₀ ∈ (pdaT G U D B).toM.family (pdaT G U D B).verts B, A ⊆ A₀ :=
    (pda_fams_spec M hM G U k D B).2.2.2.2 F' (pda_kept_sub M G U k D B F' hF).1
  have hres := MGraph.Proved.family_restrict (pdaT G U D B).toM 1 (pdaT G U D B).verts B hBV
    hpiB F' hsub Shat
  have hS'X : Shat ∩ pdaXV G U D B F' ⊆ pdaXV G U D B F' := Finset.inter_subset_right
  have hcov : ∀ Q ∈ MGraph.Qp B F', ∃ v ∈ Q, v ∈ Shat ∩ pdaXV G U D B F' :=
    fun Q hQ => hres.2.2.2.2 hhit Q hQ
  have hin := hres.2.2.1 hSpi
  refine ⟨toLocal (pdaXV G U D B F') (Shat ∩ pdaXV G U D B F'), ?_, ?_, ?_⟩
  · calc (toLocal (pdaXV G U D B F') (Shat ∩ pdaXV G U D B F')).card
        ≤ (Shat ∩ pdaXV G U D B F').card := pda_toLocal_card_le _ _
      _ ≤ Shat.card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ k - D.card := hSk
  · intro q hq
    unfold pdaQs at hq
    obtain ⟨Q, hQm, rfl⟩ := List.mem_map.mp hq
    obtain ⟨v, hvQ, hvS⟩ := hcov Q (Finset.mem_toList.mp hQm)
    refine (pda_toLocal_meets _ Q _).mpr ⟨v, hvQ, ?_⟩
    rw [pda_fromLocal_toLocal _ _ hS'X]
    exact hvS
  · unfold pdaJG
    rw [pda_toGraph_inPi, pda_fromLocal_toLocal _ _ hS'X]
    exact hin

-- proof of `pda_branch_lift` by claude-haiku (fallback, compile round 3)
/-- Every local solution of a branch lifts to a solution of `G[U]`.
Proof: let `S'' = fromLocal (pdaXV …) S ⊆ V(G') ⊆ t.verts ⊆ U \ D`
(`pda_fromLocal_subset`, `MGraph.Proved.family_restrict` first part,
`pda_t_props`). `G'[V(G') \ S''] ∈ Π_1` (`pda_toGraph_inPi`); `S''` meets every
set of `Q'` (`pda_toLocal_meets`). `MGraph.Proved.family_lift_pi` (with
`hsub` (S4) and `hsound` (S3) of `pda_fams_spec`, `pda_kept_sub`) gives
`Ĥ - S'' ∈ Π_1`; `ShortState.Proved.shortening_lift_pi` gives
`H - S'' ∈ Π_1` and `ShortState.Proved.ofSet_inPi` turns it into
`G[(U \ D) \ S''] ∈ Π_1`; `(U \ D) \ S'' = U \ (S'' ∪ D)` (`ext`; `simp`;
`tauto`). Size: `|S'' ∪ D| ≤ |S| + |D| ≤ (k - |D|) + |D| = k`
(`card_union_le`, `pda_fromLocal_card`, `|D| < k`). `S'' ∪ D ⊆ U` as
`D ⊆ A₀ ⊆ U`. -/
theorem pda_branch_lift (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (hA0 : A0 ⊆ U) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B)
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B) (S : Finset (Fin (pdaJG G U D B F').n))
    (hS : S.card ≤ k - D.card) (hSQ : ∀ q ∈ pdaQs G U D B F', ∃ v ∈ q, v ∈ S)
    (hpi : (pdaJG G U D B F').toM.InPi 1 (univ \ S)) :
    fromLocal (pdaXV G U D B F') S ∪ D ⊆ U ∧ (fromLocal (pdaXV G U D B F') S ∪ D).card ≤ k ∧
      PiPD G (U \ (fromLocal (pdaXV G U D B F') S ∪ D)) := by
  obtain ⟨-, -, hBV, hVU, hpiB, hst, hpi0⟩ := pda_t_props G U A0 k D B hok
  have hwf0 : (ShortState.ofSet G.toM (U \ D)).WF := ShortState.Proved.ofSet_wf G.toM (U \ D)
  have hBs : B ⊆ (ShortState.ofSet G.toM (U \ D)).verts := by
    show B ⊆ U \ D
    exact hok.2.2.1
  have hsub : ∀ A ∈ F', ∃ A₀ ∈ (pdaT G U D B).toM.family (pdaT G U D B).verts B, A ⊆ A₀ :=
    (pda_fams_spec M hM G U k D B).2.2.2.2 F' (pda_kept_sub M G U k D B F' hF).1
  have hsound : ∀ X : Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges}),
      MGraph.Hits X F' → MGraph.Hits X ((pdaT G U D B).toM.family (pdaT G U D B).verts B) :=
    fun X hX => (pda_fams_spec M hM G U k D B).2.2.2.1 F' (pda_kept_sub M G U k D B F' hF).1 X hX
  have hXV : pdaXV G U D B F' ⊆ (pdaT G U D B).verts :=
    (MGraph.Proved.family_restrict (pdaT G U D B).toM 1 (pdaT G U D B).verts B hBV hpiB F' hsub
      ∅).1
  have hS''X := pda_fromLocal_subset (pdaXV G U D B F') S
  have hQ : ∀ Q ∈ MGraph.Qp B F', ∃ v ∈ Q, v ∈ fromLocal (pdaXV G U D B F') S := by
    intro Q hQ
    have hmem : toLocal (pdaXV G U D B F') Q ∈ pdaQs G U D B F' := by
      unfold pdaQs
      exact List.mem_map_of_mem (Finset.mem_toList.mpr hQ)
    exact (pda_toLocal_meets _ Q S).mp (hSQ _ hmem)
  have hH : ((pdaT G U D B).toM.G' (pdaT G U D B).verts B F').InPi 1
      (pdaXV G U D B F' \ fromLocal (pdaXV G U D B F') S) :=
    (pda_toGraph_inPi _ _ S 1).mp hpi
  have hLift := MGraph.Proved.family_lift_pi (pdaT G U D B).toM 1 (pdaT G U D B).verts B hBV
    hpiB F' hsub hsound (fromLocal (pdaXV G U D B F') S) hS''X hQ hH
  have hS0 := ShortState.Proved.shortening_lift_pi 1 B hwf0 hBs hpi0 hst
    (fromLocal (pdaXV G U D B F') S) hLift
  have hG : G.toM.InPi 1 ((U \ D) \ fromLocal (pdaXV G U D B F') S) :=
    (ShortState.Proved.ofSet_inPi G.toM (U \ D) 1 Finset.sdiff_subset).mp hS0
  have hset : (U \ D) \ fromLocal (pdaXV G U D B F') S =
      U \ (fromLocal (pdaXV G U D B F') S ∪ D) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hS''U : fromLocal (pdaXV G U D B F') S ⊆ U \ D := fun x hx => hVU (hXV (hS''X hx))
  refine ⟨Finset.union_subset (hS''U.trans Finset.sdiff_subset) (hok.1.trans hA0), ?_, ?_⟩
  · have h1 := Finset.card_union_le (fromLocal (pdaXV G U D B F') S) D
    have h3 : (fromLocal (pdaXV G U D B F') S).card = S.card :=
      pda_fromLocal_card (pdaXV G U D B F') S
    have h2 := hok.2.1
    omega
  · unfold PiPD
    rw [← hset]
    exact hG

/-- The branch of a kept family hit by `X_Ŝ` answers.
Proof: `pda_br_eq`; `pda_pdBranch_some` with `hQ` from `pda_Qs_props`,
`hsat` from `pda_branch_local_good` and `pda_psi_sat_of`, and `hgood` from
`pda_branch_lift`. -/
theorem pda_br_some (M : Model DelOps ℕ) (hM : CoreAdmissible M) {T : ℕ} (ρ : Tape T)
    (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (hA0 : A0 ⊆ U) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) (Shat : Finset (Fin G.n))
    (hSt : Shat ⊆ (pdaT G U D B).verts) (hSk : Shat.card ≤ k - D.card)
    (hSpi : (pdaT G U D B).toM.InPi 1 ((pdaT G U D B).verts \ Shat))
    (F' : Finset (Finset (FSym (Fin G.n) {e // e ∈ (pdaT G U D B).edges})))
    (hF : F' ∈ pdaKept M G U k D B)
    (hhit : MGraph.Hits ((pdaT G U D B).toM.XS (pdaT G U D B).verts B Shat) F') :
    (pdaBr G U k D B F').eval (withTape M ρ) ≠ none := by
  obtain ⟨hQ, -⟩ := pda_Qs_props M hM G U A0 k D B hok F' hF
  obtain ⟨S, hS, hSQ, hpi⟩ := pda_branch_local_good M hM G U A0 k D B hok Shat hSt hSk hSpi F' hF hhit
  rw [pda_br_eq]
  exact pda_pdBranch_some M hM ρ G U D k _ _ _ _ _ hQ S hS hSQ hpi
    (fun S' h1 h2 h3 => pda_branch_lift M hM G U A0 k hA0 D B hok F' hF S' h1 h2 h3)

/-- A tuple `(D, B)` with `D ⊆ S₀` leads to an answer.
Proof: `pda_project` gives `Ŝ`, `pda_exists_kept` a kept `F'` hit by `X_Ŝ`,
`pda_br_some` makes its branch answer; `pda_firstSome_eval_none_iff`. -/
theorem pda_tuple_success (M : Model DelOps ℕ) (hM : CoreAdmissible M) {T : ℕ} (ρ : Tape T)
    (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (hA0 : A0 ⊆ U) (D B : Finset (Fin G.n))
    (hok : pdaTupleOK G U A0 k D B) (S0 : Finset (Fin G.n)) (hS0U : S0 ⊆ U)
    (hS0k : S0.card ≤ k) (hS0 : PiPD G (U \ S0)) (hDS : D ⊆ S0) :
    (firstSome (pdaKept M G U k D B) (pdaBr G U k D B)).eval (withTape M ρ) ≠ none := by
  obtain ⟨Shat, hSt, hSk, hSpi⟩ := pda_project G U A0 k D B hok S0 hS0U hS0k hS0 hDS
  obtain ⟨F', hF, hhit⟩ := pda_exists_kept M hM G U A0 k D B hok Shat hSt hSk hSpi
  intro hnone
  exact pda_br_some M hM ρ G U A0 k hA0 D B hok Shat hSt hSk hSpi F' hF hhit
    ((pda_firstSome_eval_none_iff _ _ _).1 hnone F' hF)

/-- A good structural trial (a solution, or a tuple with `D ⊆ S₀`) makes the
whole trial answer.
Proof: `pda_oneTrial_eval`; split on the result (`cases h : …`); `sol`:
`some _ ≠ none`; `tuple`: `pda_tuple_ok` and `pda_tuple_success`; `fail`:
`hgood` is `False`. -/
theorem pda_good_imp (M : Model DelOps ℕ) (hM : CoreAdmissible M) {T : ℕ} (ρ : Tape T)
    (G : Graph) (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ) (hpre : CompPre PiPD G U A0 k)
    (S0 : Finset (Fin G.n)) (hS0U : S0 ⊆ U) (hS0k : S0.card ≤ k) (hS0 : PiPD G (U \ S0))
    (hgood : match (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
          (withTape M ρ) with
      | .sol _ => True
      | .tuple D _ => D ⊆ S0
      | .fail => False) :
    (pdOneTrial G U A0 k pre).eval (withTape M ρ) ≠ none := by
  rw [pda_oneTrial_eval]
  revert hgood
  cases h : (structTrial G U A0 k (pdQ k) 1 0 (fun D => PiPD G (U \ D)) pre).eval
      (withTape M ρ) with
  | fail => intro hg; exact hg.elim
  | sol D => intro _; simp
  | tuple D B =>
    intro hg
    exact pda_tuple_success M hM ρ G U A0 k hpre.1 D B (pda_tuple_ok M ρ G U A0 k pre hpre D B h)
      S0 hS0U hS0k hS0 hg

/-- One trial answers with probability at least `e^{-6k/q}` on long tapes.
Proof: `(Proved.pd_trial M G U A0 k pre hpre).2 S0 …` gives `T₀`;
`rnd_tapeProb_mono` with `pda_good_imp`. -/
theorem pda_trial_prob (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) (pre : List ℕ) (hpre : CompPre PiPD G U A0 k)
    (hsol : ∃ S, IsSolOn PiPD G U S k) :
    ∃ T₀, ∀ T ≥ T₀, Real.exp (-6 * (k : ℝ) / pdQ k) ≤
      tapeProb T (fun ρ => (pdOneTrial G U A0 k pre).eval (withTape M ρ) ≠ none) := by
  obtain ⟨S0, hS0U, hS0k, hS0⟩ := hsol
  obtain ⟨T₀, hT₀⟩ := (Proved.pd_trial M G U A0 k pre hpre).2 S0 hS0U hS0k hS0
  exact ⟨T₀, fun T hT => le_trans (hT₀ T hT) (rnd_tapeProb_mono T _ _
    (fun ρ hρ => pda_good_imp M hM ρ G U A0 k pre hpre S0 hS0U hS0k hS0 hρ))⟩

/-! ## Amplification over the trials -/

-- proof of `pda_indep_split` by claude-haiku (fallback, compile round 1)
/-- The failure of trial `t₀` is independent of the failures of the trials in
`l ∌ t₀`.
Proof: `pda_tapeProb_indep` with `s = (range T).filter (fun p => ∃ l', p =
addr (r :: t₀ :: l'))` (classical). `h₁`: tapes agreeing on `s` agree on every
`addr (r :: t₀ :: l')` (inside the tape it is in `s`; outside both read `0`,
`pda_readTape_out`), so `pda_oneTrial_local` applies. `h₂`: for `t ∈ l`,
`t ≠ t₀`, `addr (r :: t :: l') ∉ s` (`rtr_addr_injective`, `List.cons.inj`),
so `pda_oneTrial_local` applies to each `t`; `forall_congr`. -/
theorem pda_indep_split (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ)
    (t₀ : ℕ) (l : List ℕ) (ht : t₀ ∉ l) :
    tapeProb T (fun ρ => (pdOneTrial G U A0 k [r, t₀]).eval (withTape M ρ) = none ∧
        ∀ t ∈ l, (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) =
      tapeProb T (fun ρ => (pdOneTrial G U A0 k [r, t₀]).eval (withTape M ρ) = none) *
        tapeProb T (fun ρ => ∀ t ∈ l, (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = (Finset.range T).filter
      (fun p => ∃ l', p = addr (r :: t₀ :: l')) := ⟨_, rfl⟩
  have hmem_s : ∀ p, p ∈ s ↔ p < T ∧ ∃ l', p = addr (r :: t₀ :: l') := by
    intro p
    rw [hs, Finset.mem_filter, Finset.mem_range]
  have h₁ : ∀ ρ ρ' : Tape T, (∀ p ∈ s, ∀ n, readTape ρ p n = readTape ρ' p n) →
      ((pdOneTrial G U A0 k [r, t₀]).eval (withTape M ρ) = none ↔
        (pdOneTrial G U A0 k [r, t₀]).eval (withTape M ρ') = none) := by
    intro ρ ρ' hyp
    have hkey : ∀ (l' : List ℕ) (n : ℕ), readTape ρ (addr (r :: t₀ :: l')) n =
        readTape ρ' (addr (r :: t₀ :: l')) n := by
      intro l' n
      by_cases hp : addr (r :: t₀ :: l') < T
      · exact hyp _ ((hmem_s _).mpr ⟨hp, l', rfl⟩) n
      · exact pda_readTape_out ρ ρ' _ n hp
    rw [pda_oneTrial_local M ρ ρ' G U A0 k r t₀ hkey]
  have h₂ : ∀ ρ ρ' : Tape T, (∀ p, p ∉ s → ∀ n, readTape ρ p n = readTape ρ' p n) →
      ((∀ t ∈ l, (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) ↔
        (∀ t ∈ l, (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ') = none)) := by
    intro ρ ρ' hyp
    have key : ∀ t ∈ l, (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) =
        (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ') := by
      intro t htl
      apply pda_oneTrial_local M ρ ρ' G U A0 k r t
      intro l' n
      apply hyp _ _ n
      intro hmem
      obtain ⟨-, l'', hl''⟩ := (hmem_s _).mp hmem
      have h3 := rtr_addr_injective hl''
      simp only [List.cons.injEq, true_and] at h3
      exact ht (by rw [← h3.1]; exact htl)
    exact ⟨fun h t htl => by rw [← key t htl]; exact h t htl,
      fun h t htl => by rw [key t htl]; exact h t htl⟩
  exact pda_tapeProb_indep s (fun ρ => (pdOneTrial G U A0 k [r, t₀]).eval (withTape M ρ) = none)
    (fun ρ => ∀ t ∈ l, (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) h₁ h₂

-- proof of `pda_allfail_le` by claude-haiku (fallback, compile round 2)
/-- All trials in a duplicate-free list fail with probability at most
`(1 - p)^{|l|}` when each fails with probability at most `1 - p`.
Proof: induction on `l`. `[]`: `rnd_tapeProb_le_one`. `t :: l`:
`List.forall_mem_cons`, `pda_indep_split` (`List.nodup_cons`), then
`mul_le_mul` with `rnd_tapeProb_nonneg` and `0 ≤ 1 - p`; `pow_succ`. -/
theorem pda_allfail_le (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ)
    (p : ℝ) (hp1 : p ≤ 1) :
    ∀ l : List ℕ, l.Nodup →
      (∀ t ∈ l, tapeProb T (fun ρ => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) ≤
        1 - p) →
      tapeProb T (fun ρ => ∀ t ∈ l, (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) ≤
        (1 - p) ^ l.length := by
  intro l
  induction l with
  | nil =>
    intro _ _
    rw [List.length_nil, pow_zero]
    exact rnd_tapeProb_le_one T _
  | cons t l ih =>
    intro hnd hall
    have hnd' := List.nodup_cons.mp hnd
    have hfirst := hall t (by simp)
    have hrest := ih hnd'.2 (fun t' ht' => hall t' (List.mem_cons_of_mem t ht'))
    have hindep := pda_indep_split M G U A0 k r T t l hnd'.1
    have hfun : (fun ρ : Tape T => ∀ t' ∈ t :: l, (pdOneTrial G U A0 k [r, t']).eval (withTape M ρ) = none) =
        (fun ρ : Tape T => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none ∧
          ∀ t' ∈ l, (pdOneTrial G U A0 k [r, t']).eval (withTape M ρ) = none) := by
      funext ρ
      exact propext List.forall_mem_cons
    rw [hfun, hindep]
    calc tapeProb T (fun ρ => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) *
          tapeProb T (fun ρ => ∀ t' ∈ l, (pdOneTrial G U A0 k [r, t']).eval (withTape M ρ) = none)
        ≤ (1 - p) * (1 - p) ^ l.length :=
          mul_le_mul hfirst hrest (rnd_tapeProb_nonneg _ _) (by linarith)
      _ = (1 - p) ^ (l.length + 1) := by ring

/-- The number of trials is at least `ln(3n) / e^{-6k/q}`.
Proof: `unfold pdTrials`; `div_eq_mul_inv`, `Real.exp_neg`, `inv_inv`,
`-6 * k / q = -(6 * k / q)` (`neg_mul`, `neg_div`), `mul_comm`;
`Nat.le_ceil`. -/
theorem pda_trials_ge (n k : ℕ) :
    Real.log (3 * (n : ℝ)) / Real.exp (-6 * (k : ℝ) / pdQ k) ≤ (pdTrials n k : ℝ) := by
  unfold pdTrials
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  congr 2
  ring

/-- One `T₀` for all trials `t < τ`.
Proof: `rnd_uniform_T0` over `Fin (pdTrials G.n k)` with
`P t T = (e^{-6k/q} ≤ tapeProb T (trial t answers))`, each from
`pda_trial_prob` with `pre = [r, t]`. -/
theorem pda_uniform_T0 (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k r : ℕ) (hpre : CompPre PiPD G U A0 k)
    (hsol : ∃ S, IsSolOn PiPD G U S k) :
    ∃ T₀, ∀ T ≥ T₀, ∀ t ∈ List.range (pdTrials G.n k), Real.exp (-6 * (k : ℝ) / pdQ k) ≤
      tapeProb T (fun ρ => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) ≠ none) := by
  obtain ⟨T₀, hT₀⟩ := rnd_uniform_T0 (α := Fin (pdTrials G.n k))
    (fun t T => Real.exp (-6 * (k : ℝ) / pdQ k) ≤
      tapeProb T (fun ρ => (pdOneTrial G U A0 k [r, t.val]).eval (withTape M ρ) ≠ none))
    (fun t => pda_trial_prob M hM G U A0 k [r, t.val] hpre hsol)
  exact ⟨T₀, fun T hT t ht => hT₀ T hT ⟨t, List.mem_range.1 ht⟩⟩

-- proof of `pda_fail_le` by claude-haiku (fallback, compile round 3)
/-- If every trial answers with probability at least `p = e^{-6k/q}`, the
compression step fails with probability at most `1/(3n)`.
Proof: `p ∈ (0, 1]` (`Real.exp_pos`, `Real.exp_le_one_iff`, the exponent
`-6k/q ≤ 0` as `q ≥ 32`, `pdt_pdQ_ge`). Each trial fails with probability
`≤ 1 - p` (`rnd_tapeProb_not`, `ne_eq`, `not_not`). The compression step
fails iff all trials fail (`pda_compress_eq`, `pda_firstSome_eval_none_iff`,
`rnd_tapeProb_mono`); `pda_allfail_le` on `List.range τ`
(`List.nodup_range`, `List.length_range`) gives `≤ (1 - p)^τ`, and
`amplification` with `N = 3n ≥ 1` (`pda_k_lt_n`) and `pda_trials_ge` gives
`≤ 1/(3n)`. -/
theorem pda_fail_le (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ)
    (hpre : CompPre PiPD G U A0 k)
    (h : ∀ t ∈ List.range (pdTrials G.n k), Real.exp (-6 * (k : ℝ) / pdQ k) ≤
      tapeProb T (fun ρ => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) ≠ none)) :
    tapeProb T (fun ρ => (pdCompress G U A0 k r).eval (withTape M ρ) = none) ≤
      1 / (3 * G.n : ℝ) := by
  have hk := pda_k_lt_n G U A0 k hpre
  have hq32 : (32 : ℝ) ≤ (pdQ k : ℝ) := by exact_mod_cast pdt_pdQ_ge k
  have hq : (0 : ℝ) < (pdQ k : ℝ) := by linarith
  have hp0 : 0 < Real.exp (-6 * (k : ℝ) / pdQ k) := Real.exp_pos _
  have hp1 : Real.exp (-6 * (k : ℝ) / pdQ k) ≤ 1 := by
    rw [Real.exp_le_one_iff, div_le_iff₀ hq]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hneg : ∀ t, tapeProb T (fun ρ : Tape T => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) =
      1 - tapeProb T (fun ρ : Tape T => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) ≠ none) := by
    intro t
    rw [← rnd_tapeProb_not]
    congr 1
    funext ρ
    simp only [ne_eq, not_not]
  have hfail : ∀ t ∈ List.range (pdTrials G.n k),
      tapeProb T (fun ρ : Tape T => (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) ≤
        1 - Real.exp (-6 * (k : ℝ) / pdQ k) := by
    intro t ht
    rw [hneg t]
    linarith [h t ht]
  have hfun : (fun ρ : Tape T => (pdCompress G U A0 k r).eval (withTape M ρ) = none) =
      (fun ρ : Tape T => ∀ t ∈ List.range (pdTrials G.n k),
        (pdOneTrial G U A0 k [r, t]).eval (withTape M ρ) = none) := by
    funext ρ
    rw [pda_compress_eq]
    exact propext (pda_firstSome_eval_none_iff _ _ _)
  rw [hfun]
  have hall := pda_allfail_le M G U A0 k r T _ hp1 (List.range (pdTrials G.n k))
    List.nodup_range hfail
  rw [List.length_range] at hall
  have hN : (1 : ℝ) ≤ 3 * (G.n : ℝ) := by
    have h1 : 1 ≤ G.n := by omega
    have h2 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast h1
    linarith
  have hamp := amplification _ hp0 hp1 (3 * (G.n : ℝ)) hN (pdTrials G.n k) (pda_trials_ge G.n k)
  exact hall.trans hamp

/-- The compression step succeeds with probability at least `1 - 1/(3n)` on long
tapes.
Proof: `pda_uniform_T0` gives `T₀`; for `T ≥ T₀`, `pda_fail_le` and
`rnd_ne_none_ge`. -/
theorem pda_compress_prob (M : Model DelOps ℕ) (hM : CoreAdmissible M) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k r : ℕ) (hpre : CompPre PiPD G U A0 k)
    (hsol : ∃ S, IsSolOn PiPD G U S k) :
    ∃ T₀, ∀ T ≥ T₀, 1 - 1 / (3 * G.n : ℝ) ≤
      tapeProb T (fun ρ => (pdCompress G U A0 k r).eval (withTape M ρ) ≠ none) := by
  obtain ⟨T₀, hT₀⟩ := pda_uniform_T0 M hM G U A0 k r hpre hsol
  exact ⟨T₀, fun T hT => rnd_ne_none_ge T _ _ (pda_fail_le M G U A0 k r T hpre (hT₀ T hT))⟩

/-! ## `thm:pd` from `lem:itercomp` -/

/-- `G[∅]` is a pseudoforest.
Proof: `unfold PiPD MGraph.InPi`; no vertex in `∅`. -/
theorem pda_piPD_empty (G : Graph) : PiPD G ∅ := by
  intro v hv
  simp at hv

/-- Pseudoforests are hereditary.
Proof: `unfold PiPD`; `MGraph.famInPi_mono`. -/
theorem pda_piPD_hered (G : Graph) (X Y : Finset (Fin G.n)) (hYX : Y ⊆ X) (hX : PiPD G X) :
    PiPD G Y := by
  exact MGraph.famInPi_mono _ hX hYX

-- proof of `pda_final_time` by claude-haiku (fallback, compile round 1)
/-- The time of `lem:itercomp` fits the bound: `n (cost(step) + f) ≤ f'` with
`f = 2^{C x} P^C` and `f' = 2^{(C + Cst + 2) x} P^{C + Cst + 2}`.
Proof: `pda_bnd_target` backwards; `n ≤ P ≤ pdaBnd 1`, `cost(step) ≤ P^{Cst}
≤ pdaBnd Cst` (`pda_Bnd_basic`), `pda_Bnd_add`, `pda_Bnd_mul`,
`pda_Bnd_basic` (monotonicity). -/
theorem pda_final_time (M : Model DelOps ℕ) (C Cst : ℕ)
    (hst : ∀ G : Graph, (M.cost (DelOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cst)
    (G : Graph) (k : ℕ) :
    (G.n : ℝ) * ((M.cost (DelOps.step G) : ℝ) +
        (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C) ≤
      (2 : ℝ) ^ (((C + Cst + 2 : ℕ) : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) *
        ((G.size : ℝ) + 2) ^ (C + Cst + 2) := by
  have hB := pda_bnd_target C G k
  have hB' := pda_bnd_target (C + Cst + 2) G k
  rw [← hB', ← hB]
  have hc0 : (0 : ℝ) ≤ (M.cost (DelOps.step G) : ℝ) := Nat.cast_nonneg _
  have hpB : 0 ≤ pdaBnd C G k := le_trans zero_le_one (pda_Bnd_basic G k C C le_rfl).2.1
  have hcost : (M.cost (DelOps.step G) : ℝ) ≤ pdaBnd Cst G k :=
    le_trans (hst G) (pda_Bnd_basic G k Cst Cst le_rfl).2.2.1
  have hsum := pda_Bnd_add G k Cst C _ _ hcost le_rfl
  have hn1 : (G.n : ℝ) ≤ pdaBnd 1 G k := by
    have h1 := (pda_Bnd_basic G k 1 1 le_rfl).2.2.1
    rw [pow_one] at h1
    have h2 : (G.n : ℝ) ≤ (G.size : ℝ) := by
      unfold Graph.size
      exact_mod_cast Nat.le_add_right _ _
    linarith
  have hmul := pda_Bnd_mul G k 1 (Cst + C + 1) (G.n : ℝ) _ (Nat.cast_nonneg _)
    (add_nonneg hc0 hpB) hn1 hsum
  exact hmul.trans (pda_Bnd_basic G k (1 + (Cst + C + 1)) (C + Cst + 2) (by omega)).1

/-! ## The targets -/

namespace Proved

/-- The compression step of `thm:pd` meets the hypotheses of
`itercomp_random` with `f G k = 2^{C k / s(k)^{1/19}} (|I| + 2)^C`: for every
admissible model it is sound for every tape, succeeds on at least a
`1 - 1/(3n)` fraction of long enough tapes when a solution exists, reads only
the addresses `addr (r :: _)`, and runs within the bound for every tape. -/
theorem pd_compress_spec (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ,
      (∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
        CompPre PiPD G U A0 k →
        match (pdCompress G U A0 k r).eval (withTape M ρ) with
        | none => True
        | some S => IsSolOn PiPD G U S k) ∧
      (∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
        CompPre PiPD G U A0 k → (∃ S, IsSolOn PiPD G U S k) →
        ∃ T₀, ∀ T ≥ T₀, 1 - 1 / (3 * G.n : ℝ) ≤
          tapeProb T (fun ρ => (pdCompress G U A0 k r).eval (withTape M ρ) ≠ none)) ∧
      (∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
        (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
        (pdCompress G U A0 k r).eval (withTape M ρ) =
          (pdCompress G U A0 k r).eval (withTape M ρ')) ∧
      (∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
        CompPre PiPD G U A0 k →
        (((pdCompress G U A0 k r).time (withTape M ρ) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C) := by
  obtain ⟨C, hC⟩ := pda_compress_time M hM
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro T ρ G U A0 k r hpre
    cases h : (pdCompress G U A0 k r).eval (withTape M ρ) with
    | none => trivial
    | some S => exact pda_compress_sound M ρ G U A0 k r hpre S h
  · intro G U A0 k r hpre hsol
    exact pda_compress_prob M hM G U A0 k r hpre hsol
  · intro G U A0 k r T ρ ρ' h
    exact pda_compress_local M G U A0 k r T ρ ρ' h
  · intro T ρ G U A0 k r hpre
    rw [← pda_bnd_target]
    exact hC T ρ G U A0 k r hpre

/-- `thm:pd`. For every admissible model (`thm:sat`, `thm:sparsify` and
polynomial `step`), the algorithm `pd`
* outputs `none` or a pseudoforest deletion set of size at most `k`, for every
  tape (so on a NO instance it outputs `none` for every tape);
* on a YES instance outputs a solution on at least `2/3` of the long enough
  tapes;
* costs at most `2^{C k / s(k)^{1/19}} (|I| + 2)^C` for every tape, where
  `s(k) = √(log₂(k+2))`, i.e. `2^{O(k / (log k)^{1/38})} |I|^{O(1)}`. -/
theorem pd_correct_and_time (M : Model DelOps ℕ) (hM : CoreAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (∀ (T : ℕ) (ρ : Tape T),
        match (pd G k).eval (withTape M ρ) with
        | none => True
        | some S => S.card ≤ k ∧ G.toM.InPi 1 (univ \ S)) ∧
      ((∃ S : Finset (Fin G.n), S.card ≤ k ∧ G.toM.InPi 1 (univ \ S)) →
        ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
          tapeProb T (fun ρ => (pd G k).eval (withTape M ρ) ≠ none)) ∧
      (∀ (T : ℕ) (ρ : Tape T),
        (((pd G k).time (withTape M ρ) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C) := by
  obtain ⟨C, hsound, hcomp, hloc, htime⟩ := Proved.pd_compress_spec M hM
  obtain ⟨Cst, hst⟩ := hM.step_cost
  have hfnn : ∀ (G : Graph) (k : ℕ),
      0 ≤ (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C :=
    fun G k => by positivity
  obtain ⟨h1, h2, h3⟩ := Proved.itercomp_random M DelOps.step pdCompress PiPD
    (fun G k => (2 : ℝ) ^ ((C : ℝ) * k / sfun k ^ ((1 : ℝ) / 19)) * ((G.size : ℝ) + 2) ^ C)
    pda_piPD_empty pda_piPD_hered hsound hcomp hloc htime hfnn
  refine ⟨C + Cst + 2, fun G k => ⟨?_, ?_, ?_⟩⟩
  · intro T ρ
    have h := h1 G k T ρ
    show match (iterComp DelOps.step pdCompress G k).eval (withTape M ρ) with
      | none => True
      | some S => S.card ≤ k ∧ G.toM.InPi 1 (univ \ S)
    revert h
    cases (iterComp DelOps.step pdCompress G k).eval (withTape M ρ) with
    | none => intro _; trivial
    | some S => intro h; exact ⟨h.2.1, h.2.2⟩
  · rintro ⟨S, hSk, hS⟩
    exact h2 G k ⟨S, subset_univ S, hSk, hS⟩
  · intro T ρ
    exact le_trans (h3 G k T ρ) (pda_final_time M C Cst hst G k)

end Proved

end SubexpDeletion
