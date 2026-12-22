module

public import SubexpDeletion.Proofs.AfdAlgHelpers
public import SubexpDeletion.Proofs.CountReduce
public import SubexpDeletion.Proofs.PdAlgMain

@[expose] public section

/-!
# `thm:afd` (`afd_correct_and_time`): the main argument

Proof of `SubexpDeletion.afd_correct_and_time`, restated as
`SubexpDeletion.Proved.afd_correct_and_time`.

Plan (prefix `afa`).

* A branch, unfolded (`afa_branch_eval`, `afa_branch_time`): draw the
  weights, ask `count` once on the padded constraints `afaPsi`, take the
  first bin `(j, t)` with an odd sum (`afa_F_odd`, by `lem:afd-count`) and
  extract `(X, M)` by the self-reduction `countReduce` (`afaUs`,
  `afa_units_iff`).
* Soundness: every `some` comes from a `sol` of the structural trial
  (`Proved.afd_trial`), from the verification `IsAFDSol` in the branch, or
  from the early exits; `A₀` is a feedback vertex set (`afa_A0_forest`).
* A valid branch (`afaRepOK`): an odd bin gives a solution
  (`afa_branch_some`); isolating weights give an odd bin (`afa_iso_odd`);
  the weights are uniform cells of the tape, so the isolation lemma with
  `R = 4|V(J)|` and `u = 2|V(J)|` gives success probability at least `1/2`
  (`afa_bernoulli`, `afa_branch_prob`).
* Branches of a tuple `(D, B)` (`afaTupleOK`): shortening and
  sparsification give kept families `F'` whose branch is valid
  (`afa_kept_repOK`) and small (`afa_J_size`, `afa_Qs_length`); if a solution
  contains `D`, some kept branch is feasible (`afa_feasible`).
* A trial: the structural trial (`Proved.afd_trial`) and the branch phase
  read disjoint tape cells, so a trial succeeds with probability
  `e^{-6k/q}/2` (`afa_trial_prob`), and `⌈4e^{6k/q}⌉` trials with
  probability `2/3` (`afa_afd_prob`).
* Time: every layer is bounded for every tape by `pdaBnd C G κ =
  2^{C κ / s(κ)^{1/19}} (|I| + 2)^C` with `κ = k + ℓ`, reusing the bound
  algebra of `thm:pd` (`afdQ κ = pdQ κ`): a branch (`afa_branch_time_le`,
  `afa_br_bnd`; every `count` query is on `n*` variables with linearly many
  literal occurrences and constraints, so `thm:ringcsp` applies), the
  structural trial, the sparsifier and the number of kept families, a trial
  (`afa_trial_bnd`), the number of trials and the whole algorithm
  (`afa_afd_bnd`).
-/

open Finset Algolean.Algorithms Cslib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-! ## A branch, unfolded -/

/-- Deterministic queries are answered by `M`. -/
theorem afa_withTape_det (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) {ι : Type} (q : DelOps ι) :
    (withTape M ρ).evalQuery (WithCoins.det q) = M.evalQuery q := rfl

/-- Deterministic queries cost as in `M`. -/
theorem afa_withTape_cost_det (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) {ι : Type}
    (q : DelOps ι) : (withTape M ρ).cost (WithCoins.det q) = M.cost q := rfl

/-- The number of variables of a branch, `max(n*, 3n + m)`. -/
noncomputable def afaNN (Nst : ℕ) (J : Graph) : ℕ := max Nst (afdVars J)

/-- The padded constraints of a branch. -/
noncomputable def afaPsi (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n))) : Constraints :=
  (afdGamma J Qs).pad (afdVars J) (afaNN Nst J - afdVars J)

/-- The literals fixed by the self-reduction: `s_v, μ_v` for every vertex. -/
def afaXs (J : Graph) : List Lit := (List.finRange J.n).flatMap (fun v => [J.sLit v, J.muLit v])

/-- The weights drawn at the addresses `pre ++ [v]`, as used by `afdBranch`. -/
noncomputable def afaW (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (pre : List ℕ) (R n : ℕ) :
    Fin n → ℕ :=
  fun v => ((drawList (Q := DelOps) pre R n).eval (withTape M ρ)).getD v.val 1

/-- The answer of the `count` query of a branch. -/
noncomputable def afaF (M : Model DelOps ℕ) (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (ws wm : Fin J.n → ℕ) : List ℕ → ℕ :=
  M.evalQuery (DelOps.count (afaNN Nst J) (afaPsi Nst J Qs) (afdForms J ws wm))

/-- The literals returned by the self-reduction for the bin `jt`. -/
noncomputable def afaUs (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (Nst : ℕ) (J : Graph)
    (Qs : List (Finset (Fin J.n))) (k' : ℕ) (ws wm : Fin J.n → ℕ) (jt : ℕ × ℕ) : List Lit :=
  (countReduce (afaNN Nst J) (afaPsi Nst J Qs) (afdForms J ws wm)
    (fun g => afdOdd J.n k' g jt.1 jt.2) (afaXs J)).eval (withTape M ρ)

open Classical in
/-- The candidate solution from the returned literals. -/
noncomputable def afaSol {n : ℕ} {J : Graph} (back : Finset (Fin J.n) → Finset (Fin n))
    (D : Finset (Fin n)) (us : List Lit) : Finset (Fin n) :=
  back (univ \ (univ : Finset (Fin J.n)).filter (fun v => J.sLit v ∈ us)) ∪ D

open Classical in
/-- A branch, evaluated. -/
theorem afa_branch_eval (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ) :
    (afdBranch G k ℓ D Nst J Qs back pre).eval (withTape M ρ) =
      match (afdBins ℓ J.n J.m (4 * J.n)).find? (fun jt => afdOdd J.n (k - D.card)
          (afaF M Nst J Qs (afaW M ρ (pre ++ [0]) (4 * J.n) J.n)
            (afaW M ρ (pre ++ [1]) (4 * J.n) J.n)) jt.1 jt.2) with
      | none => none
      | some jt =>
        if G.IsAFDSol k ℓ (afaSol back D (afaUs M ρ Nst J Qs (k - D.card)
            (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n) jt))
        then some (afaSol back D (afaUs M ρ Nst J Qs (k - D.card)
            (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n) jt))
        else none := by
  unfold afdBranch afaSol afaUs afaF afaPsi afaNN afaW afaXs
  simp only [Prog.eval_bind]
  generalize (drawList (Q := DelOps) (pre ++ [0]) (4 * J.n) J.n).eval (withTape M ρ) = wsL
  generalize (drawList (Q := DelOps) (pre ++ [1]) (4 * J.n) J.n).eval (withTape M ρ) = wmL
  rw [show (detQ (DelOps.count (max Nst (afdVars J))
          ((afdGamma J Qs).pad (afdVars J) (max Nst (afdVars J) - afdVars J))
          (afdForms J (fun v => wsL.getD v.val 1) (fun v => wmL.getD v.val 1))) :
          Prog (WithCoins DelOps) _).eval (withTape M ρ) =
      M.evalQuery (DelOps.count (max Nst (afdVars J))
          ((afdGamma J Qs).pad (afdVars J) (max Nst (afdVars J) - afdVars J))
          (afdForms J (fun v => wsL.getD v.val 1) (fun v => wmL.getD v.val 1))) from rfl]
  split
  · rename_i hf
    simp only [hf, Prog.eval_pure]
  · rename_i jt hf
    simp only [hf, Prog.eval_bind]
    split_ifs <;> rfl

/-- A branch, cost. -/
theorem afa_branch_time (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ) :
    (afdBranch G k ℓ D Nst J Qs back pre).time (withTape M ρ) ≤
      (drawList (Q := DelOps) (pre ++ [0]) (4 * J.n) J.n).time (withTape M ρ) +
      (drawList (Q := DelOps) (pre ++ [1]) (4 * J.n) J.n).time (withTape M ρ) +
      2 * M.cost (DelOps.step G) +
      M.cost (DelOps.count (afaNN Nst J) (afaPsi Nst J Qs)
        (afdForms J (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n))) +
      ∑ jt ∈ (afdBins ℓ J.n J.m (4 * J.n)).toFinset,
        (countReduce (afaNN Nst J) (afaPsi Nst J Qs)
          (afdForms J (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n))
          (fun g => afdOdd J.n (k - D.card) g jt.1 jt.2) (afaXs J)).time (withTape M ρ) := by
  classical
  have hcost : ∀ {ι : Type} (q : DelOps ι),
      (withTape M ρ).cost (WithCoins.det q) = M.cost q := fun _ => rfl
  have hev : ∀ {ι : Type} (q : DelOps ι),
      (withTape M ρ).evalQuery (WithCoins.det q) = M.evalQuery q := fun _ => rfl
  unfold afdBranch afaPsi afaNN afaW afaXs
  simp only [Prog.time_bind, Prog.time_lift, Prog.eval_lift, Prog.time_pure, hcost, hev,
    Prog.eval_bind]
  generalize (drawList (Q := DelOps) (pre ++ [0]) (4 * J.n) J.n).eval (withTape M ρ) = wsL
  generalize (drawList (Q := DelOps) (pre ++ [1]) (4 * J.n) J.n).eval (withTape M ρ) = wmL
  split
  · simp only [Prog.time_pure]
    omega
  · rename_i jt hf
    have hj : jt ∈ (afdBins ℓ J.n J.m (4 * J.n)).toFinset :=
      List.mem_toFinset.2 (List.mem_of_find?_eq_some hf)
    simp only [Prog.time_bind, Prog.time_lift, hcost]
    have hle := Finset.single_le_sum (f := fun jt : ℕ × ℕ => (countReduce (max Nst (afdVars J))
      ((afdGamma J Qs).pad (afdVars J) (max Nst (afdVars J) - afdVars J))
      (afdForms J (fun v => wsL.getD v.val 1) (fun v => wmL.getD v.val 1))
      (fun g => afdOdd J.n (k - D.card) g jt.1 jt.2)
      ((List.finRange J.n).flatMap (fun v => [J.sLit v, J.muLit v]))).time (withTape M ρ))
      (fun _ _ => Nat.zero_le _) hj
    split_ifs <;> simp only [Prog.time_pure] <;> omega

/-! ## Drawn weights -/

/-- The drawn list: entry `i` is the tape cell at `addr (pre ++ [i])`, plus one. -/
theorem afa_drawList_eval (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (pre : List ℕ) (R n : ℕ) :
    (drawList (Q := DelOps) pre R n).eval (withTape M ρ) =
      List.ofFn (fun i : Fin n => (readTape ρ (addr (pre ++ [i.val])) (R - 1)).val + 1) := by
  have hd : ∀ (p m : ℕ), (draw (Q := DelOps) p m).eval (withTape M ρ) = readTape ρ p m :=
    fun _ _ => rfl
  induction n with
  | zero => simp [drawList]
  | succ n ih =>
    simp only [drawList, Prog.eval_bind, Prog.eval_pure, ih, hd]
    rw [List.ofFn_succ', List.concat_eq_append]
    simp

/-- The drawn weights: `afaW … v = (cell at addr (pre ++ [v])) + 1`. -/
theorem afa_W_eq (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (pre : List ℕ) (R n : ℕ)
    (v : Fin n) :
    afaW M ρ pre R n v = (readTape ρ (addr (pre ++ [v.val])) (R - 1)).val + 1 := by
  unfold afaW
  rw [afa_drawList_eval]
  first
  | simp
  | (rw [List.getD_eq_getElem _ _ (by simp)]; simp)
  | (simp [List.getD_eq_getElem?_getD])
  | (simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn])

/-- The drawn weights lie in `{1, …, R}` (for `R ≥ 1`). -/
theorem afa_W_le (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (pre : List ℕ) (R n : ℕ)
    (hR : 1 ≤ R) (v : Fin n) : afaW M ρ pre R n v ≤ R := by
  have h := afa_W_eq M ρ pre R n v
  have := (readTape ρ (addr (pre ++ [v.val])) (R - 1)).isLt
  omega

/-- Drawing `n` weights in `{1, …, R}` costs `n R` (for `R ≥ 1`). -/
theorem afa_drawList_time (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (pre : List ℕ) (R n : ℕ)
    (hR : 1 ≤ R) : (drawList (Q := DelOps) pre R n).time (withTape M ρ) = n * R := by
  have hd2 : ∀ (p m : ℕ), (draw (Q := DelOps) p m).time (withTape M ρ) = m + 1 := by
    intro p m
    first
    | (rw [draw, Prog.time_lift]; rfl)
    | (simp only [draw]; rw [Prog.time_lift]; rfl)
    | rfl
  induction n with
  | zero => simp [drawList]
  | succ n ih =>
    simp only [drawList, Prog.time_bind, Prog.time_pure, Prog.eval_bind, Prog.eval_pure, ih,
      hd2, add_zero]
    rw [Nat.sub_add_cancel hR]
    ring

/-- The two draws of a branch cost `2 |V| · 4|V|`. -/
theorem afa_draws_time (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (pre : List ℕ) (n : ℕ) :
    (drawList (Q := DelOps) pre (4 * n) n).time (withTape M ρ) = n * (4 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [drawList]
  · exact afa_drawList_time M ρ pre (4 * n) n (by omega)

/-- Membership in the bins. -/
theorem afa_bins_mem (ℓ n m R : ℕ) (jt : ℕ × ℕ) :
    jt ∈ afdBins ℓ n m R ↔ jt.1 ≤ min ℓ m ∧ jt.2 ≤ 2 * n * R := by
  unfold afdBins
  rcases jt with ⟨j, t⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨j, by omega, t, by omega, rfl, rfl⟩

/-- The number of bins. -/
theorem afa_bins_card (ℓ n m R : ℕ) :
    (afdBins ℓ n m R).toFinset.card ≤ (min ℓ m + 1) * (2 * n * R + 1) := by
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  unfold afdBins
  simp [List.length_flatMap, List.sum_replicate, List.map_const']

/-! ## A branch: soundness and the self-reduction -/

/-- A branch returns only verified solutions. -/
theorem afa_branch_sound (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ) (S : Finset (Fin G.n))
    (h : (afdBranch G k ℓ D Nst J Qs back pre).eval (withTape M ρ) = some S) :
    G.IsAFDSol k ℓ S := by
  rw [afa_branch_eval] at h
  split at h
  · exact absurd h (by simp)
  · split_ifs at h with h2
    simp only [Option.some.injEq] at h
    subst h
    exact h2

/-- A valid branch: the sets of `Qs` have at most two vertices, and every
pair `(X, M) ∈ F_j` with `j ≤ ℓ` lifts to a solution `back (V \ X) ∪ D`. -/
def afaRepOK (G : Graph) (k ℓ : ℕ) (D : Finset (Fin G.n)) (J : Graph)
    (Qs : List (Finset (Fin J.n))) (back : Finset (Fin J.n) → Finset (Fin G.n)) : Prop :=
  (∀ q ∈ Qs, q.card ≤ 2) ∧
    ∀ (j : ℕ) (X M : Finset (Fin J.n)), j ≤ ℓ → J.InFj Qs (k - D.card) j X M →
      G.IsAFDSol k ℓ (back (univ \ X) ∪ D)

/-- The literals `s_v, μ_v` are on the variables below `2|V(J)|`. -/
theorem afa_xs_vars (J : Graph) : ∀ x ∈ afaXs J, x.var < 2 * J.n := by
  intro x hx
  unfold afaXs at hx
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  obtain ⟨v, rfl | rfl⟩ := hx <;> simp [Graph.sLit, Graph.muLit] <;> omega

/-- `2 |V(J)|` literals. -/
theorem afa_xs_length (J : Graph) : (afaXs J).length = 2 * J.n := by
  unfold afaXs
  rw [List.length_flatMap]
  simp [mul_comm]

/-- The padded constraints are on the variables `< N`, with `3n + m ≤ N`,
`n* ≤ N`, and at most `13(n + m) + 2|Qs| + N` literal occurrences. -/
theorem afa_psi_wf (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (hQ : ∀ q ∈ Qs, q.card ≤ 2) :
    (afaPsi Nst J Qs).VarsLt (afaNN Nst J) ∧ afdVars J ≤ afaNN Nst J ∧ Nst ≤ afaNN Nst J ∧
      (afaPsi Nst J Qs).occ ≤ 13 * (J.n + J.m) + 2 * Qs.length + afaNN Nst J := by
  obtain ⟨hV, -, hO, -, -⟩ := Proved.afdGamma_size J Qs hQ (fun _ => 1) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) (fun _ => le_rfl)
  have hNi : afdVars J ≤ afaNN Nst J := le_max_right _ _
  have hNs : Nst ≤ afaNN Nst J := le_max_left _ _
  have hw := cons_pad_wf (d := afaNN Nst J - afdVars J) hV
  have hV' : (afaPsi Nst J Qs).VarsLt (afaNN Nst J) := by
    have h := hw.1
    rwa [show afdVars J + (afaNN Nst J - afdVars J) = afaNN Nst J by omega] at h
  have hO' : (afaPsi Nst J Qs).occ = (afdGamma J Qs).occ + (afaNN Nst J - afdVars J) := hw.2
  refine ⟨hV', hNi, hNs, ?_⟩
  rw [hO']
  omega

/-- The numbers of the padded constraints are those of `afdGamma`, also with
unit clauses on the first `3n + m` variables added. -/
theorem afa_psi_numV (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n))) (us : List Lit)
    (hus : ∀ u ∈ us, u.var < afdVars J) (forms : List (List ℕ)) (v : List ℕ) :
    numV (afaNN Nst J) ((afaPsi Nst J Qs).addUnits us) forms v =
      numV (afdVars J) ((afdGamma J Qs).addUnits us) forms v := by
  have hV : (afdGamma J Qs).VarsLt (afdVars J) := afdGamma_varsLt J Qs
  have hV2 : ((afdGamma J Qs).addUnits us).VarsLt (afdVars J) := cons_varsLt_addUnits hV hus
  have e : afdVars J + (afaNN Nst J - afdVars J) = afaNN Nst J := by
    have : afdVars J ≤ afaNN Nst J := le_max_right _ _
    omega
  have h := Proved.numV_pad (afdVars J) (afaNN Nst J - afdVars J) ((afdGamma J Qs).addUnits us) forms v hV2
  rw [e] at h
  rw [← h]
  refine numV_congr_cls ?_ ?_ forms v
  rotate_left
  · rfl
  intro c
  unfold afaPsi Constraints.pad Constraints.addUnits
  simp only [List.mem_append]
  tauto

open Classical in
/-- The answer of the `count` query decides the parity of each bin. -/
theorem afa_F_odd (M : Model DelOps ℕ) (hM : CoreAdmissible M) (Nst : ℕ) (J : Graph)
    (Qs : List (Finset (Fin J.n))) (hQ : ∀ q ∈ Qs, q.card ≤ 2) (k' : ℕ) (ws wm : Fin J.n → ℕ)
    (j t : ℕ) :
    afdOdd J.n k' (afaF M Nst J Qs ws wm) j t = true ↔
      ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs k' j p.1 p.2 ∧ J.afdWeight ws wm p.1 p.2 = t)).card % 2 = 1 := by
  classical
  obtain ⟨hV, -, -, -⟩ := afa_psi_wf Nst J Qs hQ
  unfold afaF afdOdd
  rw [hM.count_correct _ _ _ hV, decide_eq_true_iff]
  have h : ∀ a, numV (afaNN Nst J) (afaPsi Nst J Qs) (afdForms J ws wm) [a, a + j, t] =
      numV (afdVars J) (afdGamma J Qs) (afdForms J ws wm) [a, a + j, t] := by
    intro a
    have := afa_psi_numV Nst J Qs [] (by simp) (afdForms J ws wm) [a, a + j, t]
    have e1 : (afaPsi Nst J Qs).addUnits [] = afaPsi Nst J Qs := by
      unfold Constraints.addUnits; simp
    have e2 : (afdGamma J Qs).addUnits [] = afdGamma J Qs := by
      unfold Constraints.addUnits; simp
    rwa [e1, e2] at this
  simp only [h]
  rw [Proved.afdGamma_count]

/-- An odd bin survives splitting. -/
theorem afa_good_split (N n k' j t : ℕ) (forms : List (List ℕ)) :
    ∀ (Γ : Constraints) (x : Lit), Γ.VarsLt N → x.var < N →
      afdOdd n k' (numV N Γ forms) j t = true →
      afdOdd n k' (numV N (Γ.addUnits [x]) forms) j t = true ∨
        afdOdd n k' (numV N (Γ.addUnits [x.neg]) forms) j t = true := by
  intro Γ x _ hx h
  unfold afdOdd at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  have hs : ∀ a, numV N Γ forms [a, a + j, t] =
      numV N (Γ.addUnits [x]) forms [a, a + j, t] + numV N (Γ.addUnits [x.neg]) forms [a, a + j, t] :=
    fun a => numV_split1 N Γ forms _ x hx
  simp only [hs, Finset.sum_add_distrib] at h
  omega

/-- A `Forall₂` relation gives a partner for every element on the left. -/
theorem afa_forall₂_mem {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {x : α}, x ∈ l₁ → ∃ u ∈ l₂, R x u
  | _, _, .nil, _, hx => by simp at hx
  | _, _, .cons hab hrest, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨u, hu, h⟩ := afa_forall₂_mem hrest hx
      exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem afa_units_iff_memvar (xs us : List Lit)
    (h : List.Forall₂ (fun x y => y = x ∨ y = x.neg) xs us) :
    ∀ z ∈ us, ∃ x ∈ xs, z.var = x.var := by
  induction h with
  | nil => intro z hz; simp at hz
  | @cons x y xs' us' hR _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · refine ⟨x, by simp, ?_⟩
      rcases hR with h1 | h1 <;> simp [h1, Lit.neg]
    · obtain ⟨w, hw, hv⟩ := ih z hz'
      exact ⟨w, List.mem_cons_of_mem _ hw, hv⟩

theorem afa_units_iff_aux (β : ℕ → Bool) (xs us : List Lit)
    (h : List.Forall₂ (fun x y => y = x ∨ y = x.neg) xs us) :
    (xs.map Lit.var).Nodup → (∀ x ∈ xs, x.pos = true) →
      ((∀ l ∈ us, l.eval β = true) ↔ ∀ x ∈ xs, β x.var = decide (x ∈ us)) := by
  induction h with
  | nil => intro _ _; simp
  | @cons x y xs' us' hR htail ih =>
    intro hnd hpos
    have hn : (x.var :: xs'.map Lit.var).Nodup := by simpa using hnd
    have hn1 : x.var ∉ xs'.map Lit.var := (List.nodup_cons.mp hn).1
    have hnd' : (xs'.map Lit.var).Nodup := (List.nodup_cons.mp hn).2
    have hxpos : x.pos = true := hpos x (by simp)
    have hpos' : ∀ w ∈ xs', w.pos = true := fun w hw => hpos w (by simp [hw])
    have IH := ih hnd' hpos'
    have hyv : y.var = x.var := by rcases hR with h1 | h1 <;> simp [h1, Lit.neg]
    have hwv : ∀ w ∈ xs', w.var ≠ x.var := fun w hw heq => hn1 (List.mem_map.mpr ⟨w, hw, heq⟩)
    have hnotus : x ∉ us' := by
      intro hm
      obtain ⟨w, hw, hv⟩ := afa_units_iff_memvar xs' us' htail x hm
      exact hn1 (List.mem_map.mpr ⟨w, hw, hv.symm⟩)
    have hmemx : decide (x ∈ y :: us') = decide (x = y) := by
      simp [hnotus]
    have hweq : ∀ w ∈ xs', decide (w ∈ y :: us') = decide (w ∈ us') := by
      intro w hw
      have hne : w ≠ y := fun e => hwv w hw (by rw [e, hyv])
      simp [hne]
    have hall : (∀ w ∈ xs', β w.var = decide (w ∈ y :: us')) ↔
        (∀ w ∈ xs', β w.var = decide (w ∈ us')) := by
      constructor
      · intro H w hw
        rw [← hweq w hw]; exact H w hw
      · intro H w hw
        rw [hweq w hw]; exact H w hw
    simp only [List.forall_mem_cons]
    rw [hmemx, hall, IH]
    refine and_congr ?_ Iff.rfl
    rcases hR with h1 | h1
    · rw [h1]; simp [Lit.eval, hxpos]
    · have hne : x ≠ x.neg := by
        intro e
        have := congrArg Lit.pos e
        simp [Lit.neg, hxpos] at this
      have hd : decide (x = x.neg) = false := by simp [hne]
      rw [h1, hd]; simp [Lit.eval, Lit.neg, hxpos]

theorem afa_units_iff_nodup (J : Graph) : ((afaXs J).map Lit.var).Nodup := by
  unfold afaXs
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · have := v.isLt
    simp [Graph.sLit, Graph.muLit] <;> omega
  · refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_finRange _)
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro c hc1 hc2
    have ha := a.isLt
    have hb := b.isLt
    have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    simp [Graph.sLit, Graph.muLit] at hc1 hc2
    omega

-- proof of `afa_units_iff` by claude-haiku (fallback, compile round 3)
open Classical in
/-- Reading the pair off the literals of the self-reduction: if `us` has the
shape of `afaXs J` (each literal or its negation), then all of `us` are true
iff `s_v = [v ∈ X]` and `μ_v = [v ∈ M]` for every `v`, with
`X = {v : s_v ∈ us}` and `M = {v : μ_v ∈ us}`.
Proof: `unfold afaXs` in `h`; `List.forall₂` over a `flatMap` of pairs
(`List.forall₂_iff_get` or induction on `List.finRange`): `us` lists, for
each `v`, `s_v` or `¬s_v`, then `μ_v` or `¬μ_v`. The variables `v` and
`|V| + v` are distinct for distinct literals (`Graph.sLit`, `Graph.muLit`,
`Lit.neg`), so `s_v ∈ us` iff the `s`-entry of `v` is positive; then
`Lit.eval`, `decide_eq_true_iff`. -/
theorem afa_units_iff (J : Graph) (us : List Lit)
    (h : List.Forall₂ (fun x y => y = x ∨ y = x.neg) (afaXs J) us) (β : ℕ → Bool) :
    (∀ l ∈ us, l.eval β = true) ↔
      ∀ v : Fin J.n, β (J.sLit v).var = decide (v ∈ univ.filter (fun w => J.sLit w ∈ us)) ∧
        β (J.muLit v).var = decide (v ∈ univ.filter (fun w => J.muLit w ∈ us)) := by
  have hn := afa_units_iff_nodup J
  have hp : ∀ x ∈ afaXs J, x.pos = true := by
    intro x hx
    unfold afaXs at hx
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hx
    rcases List.mem_cons.mp hv with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl
      rfl
  rw [afa_units_iff_aux β (afaXs J) us h hn hp]
  constructor
  · intro H v
    have hs : J.sLit v ∈ afaXs J := by
      unfold afaXs; exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by simp⟩
    have hm : J.muLit v ∈ afaXs J := by
      unfold afaXs; exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by simp⟩
    exact ⟨by simpa [Finset.mem_filter] using H _ hs, by simpa [Finset.mem_filter] using H _ hm⟩
  · intro H x hx
    unfold afaXs at hx
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hx
    rcases List.mem_cons.mp hv with rfl | h2
    · simpa [Finset.mem_filter] using (H v).1
    · rcases List.mem_singleton.mp h2 with rfl
      simpa [Finset.mem_filter] using (H v).2

theorem afa_extract_var (B : ℕ) (xs ys : List Lit)
    (h : List.Forall₂ (fun x y => y = x ∨ y = x.neg) xs ys) :
    (∀ x ∈ xs, x.var < B) → ∀ y ∈ ys, y.var < B := by
  induction h with
  | nil => intro _ y hy; simp at hy
  | @cons a b l₁ l₂ hab _ ih =>
    intro hxs z hz
    rcases List.mem_cons.mp hz with h | h
    · rw [h]
      rcases hab with h' | h'
      · rw [h']
        exact hxs a (by simp)
      · rw [h']
        exact hxs a (by simp)
    · exact ih (fun x' hx' => hxs x' (by simp [hx'])) z h


/-! ## Repetitions: isolation and probability -/

/-- The encoding `(X, M) ↦ X × {s} ∪ M × {μ}` as a subset of `Fin (n + n)`. -/
def afaEnc (J : Graph) (X M : Finset (Fin J.n)) : Finset (Fin (J.n + J.n)) :=
  X.image (Fin.castAdd J.n) ∪ M.image (Fin.natAdd J.n)

-- proof of `afa_enc_inj` by claude-haiku (fallback, compile round 2)
/-- The encoding is injective.
Proof: `Finset.ext`; membership of `Fin.castAdd v` and `Fin.natAdd v` in an
encoding (`Fin.castAdd_injective`, `Fin.natAdd_injective`, and
`Fin.castAdd v ≠ Fin.natAdd w` by values, `Fin.ext_iff`, `omega`). -/
theorem afa_enc_inj (J : Graph) {X M X' M' : Finset (Fin J.n)}
    (h : afaEnc J X M = afaEnc J X' M') : X = X' ∧ M = M' := by
  have key1 : ∀ (A B : Finset (Fin J.n)) (v : Fin J.n),
      Fin.castAdd J.n v ∈ afaEnc J A B ↔ v ∈ A := by
    intro A B v
    unfold afaEnc
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨x, hx, hxv⟩ | ⟨y, hy, hyv⟩)
      · obtain rfl : x = v := Fin.ext (by simpa using congrArg Fin.val hxv)
        exact hx
      · exfalso
        have h2 := congrArg Fin.val hyv
        simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h2
        have := y.isLt
        omega
    · intro hv
      exact Or.inl ⟨v, hv, rfl⟩
  have key2 : ∀ (A B : Finset (Fin J.n)) (v : Fin J.n),
      Fin.natAdd J.n v ∈ afaEnc J A B ↔ v ∈ B := by
    intro A B v
    unfold afaEnc
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨x, hx, hxv⟩ | ⟨y, hy, hyv⟩)
      · exfalso
        have h2 := congrArg Fin.val hxv
        simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h2
        have := x.isLt
        omega
      · obtain rfl : y = v := Fin.ext (by simpa using congrArg Fin.val hyv)
        exact hy
    · intro hv
      exact Or.inr ⟨v, hv, rfl⟩
  constructor
  · ext v
    rw [← key1 X M v, ← key1 X' M' v, h]
  · ext v
    rw [← key2 X M v, ← key2 X' M' v, h]

-- proof of `afa_isoWeight_enc` by claude-haiku (fallback, compile round 3)
/-- The isolation weight of an encoding is `w(X, M)` with `w^s_v = w(s, v) + 1`,
`w^μ_v = w(μ, v) + 1`.
Proof: `unfold isoWeight afaEnc Graph.afdWeight`; `Finset.sum_union` (the two
images are disjoint, `Finset.disjoint_left`, values), `Finset.sum_image`
(`Fin.castAdd_injective`, `Fin.natAdd_injective`). -/
theorem afa_isoWeight_enc (J : Graph) {n : ℕ} (w : Fin (J.n + J.n) → Fin (n + 1))
    (X M : Finset (Fin J.n)) :
    isoWeight w (afaEnc J X M) = J.afdWeight (fun v => (w (Fin.castAdd J.n v)).val + 1)
      (fun v => (w (Fin.natAdd J.n v)).val + 1) X M := by
  unfold isoWeight afaEnc Graph.afdWeight
  rw [Finset.sum_union, Finset.sum_image, Finset.sum_image]
  all_goals first
    | (intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h))
    | (rw [Finset.disjoint_left]
       rintro a ha hb
       simp only [Finset.mem_image] at ha hb
       obtain ⟨x, -, rfl⟩ := ha
       obtain ⟨y, -, hy⟩ := hb
       have h := congrArg Fin.val hy
       simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h
       have := x.isLt
       omega)

-- proof of `afa_weight_le` by claude-haiku (fallback, compile round 2)
/-- Weights in `{0, …, R}` give `w(X, M) ≤ 2|V| R`.
Proof: `unfold Graph.afdWeight`; `Finset.sum_le_card_nsmul` twice,
`Finset.card_le_univ`, `Fintype.card_fin`; `nlinarith`. -/
theorem afa_weight_le (J : Graph) (ws wm : Fin J.n → ℕ) (R : ℕ) (hws : ∀ v, ws v ≤ R)
    (hwm : ∀ v, wm v ≤ R) (X M : Finset (Fin J.n)) : J.afdWeight ws wm X M ≤ 2 * J.n * R := by
  unfold Graph.afdWeight
  have h1 : ∑ v ∈ X, ws v ≤ ∑ v ∈ X, R := Finset.sum_le_sum (fun v _ => hws v)
  have h2 : ∑ v ∈ M, wm v ≤ ∑ v ∈ M, R := Finset.sum_le_sum (fun v _ => hwm v)
  have hX : ∑ v ∈ X, R ≤ J.n * R := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul (le_trans (Finset.card_le_univ X) (by simp)) (le_refl _)
  have hM : ∑ v ∈ M, R ≤ J.n * R := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul (le_trans (Finset.card_le_univ M) (by simp)) (le_refl _)
  have h3 : 2 * J.n * R = J.n * R + J.n * R := by ring
  linarith

-- proof of `afa_iso_odd` by claude-haiku (fallback, compile round 3)
open Classical in
/-- Isolating weights make a bin odd: if `w` has a unique minimum-weight member
in the encoded `F_j`, the bin of its weight `t ≤ 2|V|(n+1)` has exactly one
pair.
Proof: the minimum `A = afaEnc J X₀ M₀` with `(X₀, M₀) ∈ F_j`
(`Finset.mem_image`); `t = w(X₀, M₀)` (`afa_isoWeight_enc`), `t ≤ 2|V|(n+1)`
(`afa_weight_le`, `Fin.is_lt`). The bin is `{(X₀, M₀)}`: any other pair
has a different encoding (`afa_enc_inj`), hence a strictly larger weight
(`hiso`, `afa_isoWeight_enc`) (`Finset.card_eq_one`,
`Finset.eq_singleton_iff_unique_mem`). -/
theorem afa_iso_odd (J : Graph) (Qs : List (Finset (Fin J.n))) (k' j n : ℕ)
    (w : Fin (J.n + J.n) → Fin (n + 1))
    (hiso : ∃ A ∈ ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs k' j p.1 p.2)).image (fun p => afaEnc J p.1 p.2),
      ∀ A' ∈ ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs k' j p.1 p.2)).image (fun p => afaEnc J p.1 p.2),
        A' ≠ A → isoWeight w A < isoWeight w A') :
    ∃ t ≤ 2 * J.n * (n + 1),
      ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs k' j p.1 p.2 ∧
          J.afdWeight (fun v => (w (Fin.castAdd J.n v)).val + 1)
            (fun v => (w (Fin.natAdd J.n v)).val + 1) p.1 p.2 = t)).card % 2 = 1 := by
  obtain ⟨A, hA, hmin⟩ := hiso
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hA
  have hInj₀ : J.InFj Qs k' j p₀.1 p₀.2 := (Finset.mem_filter.mp hp₀).2
  have hws : ∀ v : Fin J.n, (fun v : Fin J.n => (w (Fin.castAdd J.n v)).val + 1) v ≤ n + 1 :=
    fun v => by
      show (w (Fin.castAdd J.n v)).val + 1 ≤ n + 1
      have := (w (Fin.castAdd J.n v)).isLt
      omega
  have hwm : ∀ v : Fin J.n, (fun v : Fin J.n => (w (Fin.natAdd J.n v)).val + 1) v ≤ n + 1 :=
    fun v => by
      show (w (Fin.natAdd J.n v)).val + 1 ≤ n + 1
      have := (w (Fin.natAdd J.n v)).isLt
      omega
  have hWle := afa_weight_le J (fun v : Fin J.n => (w (Fin.castAdd J.n v)).val + 1)
    (fun v : Fin J.n => (w (Fin.natAdd J.n v)).val + 1) (n + 1) hws hwm p₀.1 p₀.2
  refine ⟨_, hWle, ?_⟩
  convert (rfl : (1:ℕ) % 2 = 1) using 2
  rw [Finset.card_eq_one]
  refine ⟨p₀, ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hIp, hwp⟩
    by_contra hne
    have hmem : afaEnc J p.1 p.2 ∈ ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs k' j p.1 p.2)).image (fun p => afaEnc J p.1 p.2) :=
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIp⟩, rfl⟩
    have hne' : afaEnc J p.1 p.2 ≠ afaEnc J p₀.1 p₀.2 := fun heq =>
      hne (Prod.ext (afa_enc_inj J heq).1 (afa_enc_inj J heq).2)
    have hlt : isoWeight w (afaEnc J p₀.1 p₀.2) < isoWeight w (afaEnc J p.1 p.2) :=
      hmin _ hmem hne'
    rw [afa_isoWeight_enc, afa_isoWeight_enc, hwp] at hlt
    exact lt_irrefl _ hlt
  · rintro rfl
    exact ⟨hInj₀, rfl⟩

/-- The tape addresses of the weights of a repetition: `pre ++ [0, v]` for the
first `n` entries, `pre ++ [1, v]` for the last `n`. -/
def afaRepAddr (pre : List ℕ) (n : ℕ) : Fin (n + n) → ℕ :=
  Fin.append (fun v : Fin n => addr (pre ++ [0, v.val])) (fun v : Fin n => addr (pre ++ [1, v.val]))

-- proof of `afa_repAddr_inj` by claude-haiku (fallback, compile round 5)
/-- The weight addresses are distinct.
Proof: `Fin.addCases` on both arguments (`Fin.append_left`,
`Fin.append_right`); `rtr_addr_injective`, `List.append_cancel_left`, list
equality; `Fin.ext`. -/
theorem afa_repAddr_inj (pre : List ℕ) (n : ℕ) : Function.Injective (afaRepAddr pre n) := by
  intro a b h
  unfold afaRepAddr at h
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] at h
  all_goals first
    | (have h3 := rtr_addr_injective h
       have h4 := List.append_cancel_left h3
       simp at h4
       congr 1
       exact Fin.ext h4)
    | (have h3 := rtr_addr_injective h
       have h4 := List.append_cancel_left h3
       simp at h4
       congr 1
       exact h4)
    | (have h3 := rtr_addr_injective h
       have h4 := List.append_cancel_left h3
       simp at h4
       done)
    | (have h3 := rtr_addr_injective h
       have h4 := List.append_cancel_left h3
       simp_all [Fin.ext_iff])
    | (have h3 := rtr_addr_injective h
       simp_all [Fin.ext_iff])

-- proof of `afa_W_cells` by claude-haiku (fallback, compile round 3)
/-- The drawn weights are the cells at `afaRepAddr`.
Proof: `afa_W_eq`; `pre ++ [0] ++ [v] = pre ++ [0, v]` (`List.append_assoc`);
`afaRepAddr`, `Fin.append_left`/`Fin.append_right`. -/
theorem afa_W_cells (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (pre : List ℕ) (R n : ℕ)
    (v : Fin n) :
    afaW M ρ (pre ++ [0]) R n v = (readTape ρ (afaRepAddr pre n (Fin.castAdd n v)) (R - 1)).val + 1 ∧
      afaW M ρ (pre ++ [1]) R n v =
        (readTape ρ (afaRepAddr pre n (Fin.natAdd n v)) (R - 1)).val + 1 := by
  constructor
  · rw [afa_W_eq]
    simp [afaRepAddr, Fin.append_left, List.append_assoc]
  · rw [afa_W_eq]
    unfold afaRepAddr
    rw [Fin.append_right]
    simp only [List.append_assoc, List.singleton_append]

open Classical in
/-- An odd bin of the drawn weights makes the branch return a solution. -/
theorem afa_branch_some (M : Model DelOps ℕ) (hM : CoreAdmissible M) {T : ℕ} (ρ : Tape T)
    (G : Graph) (k ℓ : ℕ) (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph)
    (Qs : List (Finset (Fin J.n))) (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ)
    (hOK : afaRepOK G k ℓ D J Qs back) (jt : ℕ × ℕ) (hjt : jt ∈ afdBins ℓ J.n J.m (4 * J.n))
    (hodd : ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs (k - D.card) jt.1 p.1 p.2 ∧
          J.afdWeight (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n)
            p.1 p.2 = jt.2)).card % 2 = 1) :
    (afdBranch G k ℓ D Nst J Qs back pre).eval (withTape M ρ) ≠ none := by
  rw [afa_branch_eval]
  set ws := afaW M ρ (pre ++ [0]) (4 * J.n) J.n with hws
  set wm := afaW M ρ (pre ++ [1]) (4 * J.n) J.n with hwm
  obtain ⟨hV, hNi, -, -⟩ := afa_psi_wf Nst J Qs hOK.1
  have hcorr := fun Γ (hΓ : Γ.VarsLt (afaNN Nst J)) =>
    hM.count_correct (afaNN Nst J) Γ (afdForms J ws wm) hΓ
  split
  · rename_i hfind
    exfalso
    have h1 := List.find?_eq_none.1 hfind jt hjt
    rw [(afa_F_odd M hM Nst J Qs hOK.1 _ ws wm jt.1 jt.2).2 hodd] at h1
    exact h1 rfl
  · rename_i jt' hfind
    have hjt' := List.find?_some hfind
    have hmem' := (afa_bins_mem _ _ _ _ jt').1 (List.mem_of_find?_eq_some hfind)
    have hxs : ∀ x ∈ afaXs J, x.var < afaNN Nst J := fun x hx =>
      lt_of_lt_of_le (afa_xs_vars J x hx) (by unfold afdVars at hNi; omega)
    have hgood0 : afdOdd J.n (k - D.card)
        (numV (afaNN Nst J) (afaPsi Nst J Qs) (afdForms J ws wm)) jt'.1 jt'.2 = true := by
      have h2 := hjt'
      unfold afaF at h2
      rwa [hcorr _ hV] at h2
    obtain ⟨hF2, hfin⟩ := cr_spec M ρ (afaNN Nst J) (afdForms J ws wm)
      (fun g => afdOdd J.n (k - D.card) g jt'.1 jt'.2) hcorr
      (afa_good_split _ J.n (k - D.card) jt'.1 jt'.2 _) (afaXs J) (afaPsi Nst J Qs) hV hxs hgood0
    set us := (countReduce (afaNN Nst J) (afaPsi Nst J Qs) (afdForms J ws wm)
      (fun g => afdOdd J.n (k - D.card) g jt'.1 jt'.2) (afaXs J)).eval (withTape M ρ) with hus
    set X := (univ : Finset (Fin J.n)).filter (fun v => J.sLit v ∈ us) with hX
    set Mk := (univ : Finset (Fin J.n)).filter (fun v => J.muLit v ∈ us) with hMk
    have husv : ∀ u ∈ us, u.var < afdVars J := fun u hu =>
      lt_of_lt_of_le (afa_extract_var (2 * J.n) (afaXs J) us hF2 (afa_xs_vars J) u hu)
        (by unfold afdVars; omega)
    have heq : ∀ v, numV (afaNN Nst J) ((afaPsi Nst J Qs).addUnits us) (afdForms J ws wm) v =
        numV (afdVars J) ((afdGamma J Qs).addUnits (afdFix J X Mk)) (afdForms J ws wm) v := by
      intro v
      rw [afa_psi_numV Nst J Qs us husv]
      apply numV_congr
      intro β
      rw [cons_sat_addUnits, cons_sat_addUnits, afa_units_iff J us hF2 β, afdFix_eval]
      rfl
    have hodd2 : (∑ a ∈ Icc (J.n - (k - D.card)) J.n,
        numV (afdVars J) ((afdGamma J Qs).addUnits (afdFix J X Mk)) (afdForms J ws wm)
          [a, a + jt'.1, jt'.2]) % 2 = 1 := by
      have h3 := hfin
      unfold afdOdd at h3
      simp only [heq, decide_eq_true_eq] at h3
      exact h3
    have hin := ((Proved.afdGamma_restrict_odd J Qs (k - D.card) ws wm jt'.1 jt'.2 X Mk).1
      hodd2).1
    have hsol := hOK.2 jt'.1 X Mk (le_trans hmem'.1 (min_le_left _ _)) hin
    have hS : afaSol back D (afaUs M ρ Nst J Qs (k - D.card) ws wm jt') = back (univ \ X) ∪ D :=
      rfl
    rw [hS, if_pos hsol]
    exact Option.some_ne_none _

open Classical in
/-- If the weight cells isolate the encoded `F_j` (`j ≤ min(ℓ, |E(J)|)`), the
branch returns a solution. -/
theorem afa_branch_some_of_iso (M : Model DelOps ℕ) (hM : CoreAdmissible M) {T : ℕ}
    (ρ : Tape T) (G : Graph) (k ℓ : ℕ) (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph)
    (Qs : List (Finset (Fin J.n))) (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ)
    (j : ℕ) (hj : j ≤ min ℓ J.m) (hOK : afaRepOK G k ℓ D J Qs back)
    (hiso : ∃ A ∈ ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs (k - D.card) j p.1 p.2)).image (fun p => afaEnc J p.1 p.2),
      ∀ A' ∈ ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Qs (k - D.card) j p.1 p.2)).image (fun p => afaEnc J p.1 p.2),
        A' ≠ A → isoWeight (fun i => readTape ρ (afaRepAddr pre J.n i) (4 * J.n - 1)) A <
          isoWeight (fun i => readTape ρ (afaRepAddr pre J.n i) (4 * J.n - 1)) A') :
    (afdBranch G k ℓ D Nst J Qs back pre).eval (withTape M ρ) ≠ none := by
  obtain ⟨t, ht, hodd⟩ := afa_iso_odd J Qs (k - D.card) j (4 * J.n - 1)
    (fun i => readTape ρ (afaRepAddr pre J.n i) (4 * J.n - 1)) hiso
  have ht' : t ≤ 2 * J.n * (4 * J.n) := by
    rcases Nat.eq_zero_or_pos J.n with h0 | h0
    · simp [h0] at ht ⊢
      omega
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ 4 * J.n)] at ht
  have hws_eq : afaW M ρ (pre ++ [0]) (4 * J.n) J.n =
      fun v => (readTape ρ (afaRepAddr pre J.n (Fin.castAdd J.n v)) (4 * J.n - 1)).val + 1 :=
    funext fun v => (afa_W_cells M ρ pre (4 * J.n) J.n v).1
  have hwm_eq : afaW M ρ (pre ++ [1]) (4 * J.n) J.n =
      fun v => (readTape ρ (afaRepAddr pre J.n (Fin.natAdd J.n v)) (4 * J.n - 1)).val + 1 :=
    funext fun v => (afa_W_cells M ρ pre (4 * J.n) J.n v).2
  have hodd2 : ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
      (fun p => J.InFj Qs (k - D.card) j p.1 p.2 ∧
        J.afdWeight (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n)
          p.1 p.2 = t)).card % 2 = 1 := by
    rw [hws_eq, hwm_eq]
    convert hodd using 3
  exact afa_branch_some M hM ρ G k ℓ D Nst J Qs back pre hOK (j, t)
    ((afa_bins_mem _ _ _ _ _).2 ⟨hj, ht'⟩) hodd2

/-- `(1 - 1/(4n))^{2n} ≥ 1/2` (Bernoulli). -/
theorem afa_bernoulli (n : ℕ) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ (1 - 1 / ((4 * n : ℕ) : ℝ)) ^ (n + n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by push_cast; linarith
  have ha : (-2 : ℝ) ≤ -(1 / ((4 * n : ℕ) : ℝ)) := by
    have : 1 / ((4 * n : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one h4]; push_cast; linarith
    linarith
  have hb := one_add_mul_le_pow ha (n + n)
  have e : (1 : ℝ) + ((n + n : ℕ) : ℝ) * (-(1 / ((4 * n : ℕ) : ℝ))) = 1 / 2 := by
    push_cast
    field_simp
    ring
  rw [e, ← sub_eq_add_neg] at hb
  exact hb

open Classical in
/-- A branch succeeds with probability at least `1/2` on long enough tapes,
if it is valid and some `F_j` (`j ≤ min(ℓ, |E(J)|)`) is non-empty. -/
theorem afa_branch_prob (M : Model DelOps ℕ) (hM : CoreAdmissible M) (hiso : IsolationLemma)
    (G : Graph) (k ℓ : ℕ) (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph)
    (Qs : List (Finset (Fin J.n))) (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ)
    (hOK : afaRepOK G k ℓ D J Qs back)
    (hfeas : ∃ j ≤ min ℓ J.m, ∃ X Mk : Finset (Fin J.n), J.InFj Qs (k - D.card) j X Mk) :
    ∃ T₀, ∀ T ≥ T₀, (1 / 2 : ℝ) ≤
      tapeProb T (fun ρ => (afdBranch G k ℓ D Nst J Qs back pre).eval (withTape M ρ) ≠ none) := by
  obtain ⟨j, hj, X0, M0, hX⟩ := hfeas
  have hne : (((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
      (fun p : Finset (Fin J.n) × Finset (Fin J.n) => J.InFj Qs (k - D.card) j p.1 p.2)).image
        (fun p : Finset (Fin J.n) × Finset (Fin J.n) => afaEnc J p.1 p.2)).Nonempty :=
    ⟨afaEnc J X0 M0, Finset.mem_image.mpr ⟨(X0, M0),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩, rfl⟩⟩
  rcases Nat.eq_zero_or_pos J.n with h0 | hn
  · refine ⟨0, fun T _ => ?_⟩
    rw [rnd_tapeProb_of_true T _ (fun ρ => ?_)]
    · norm_num
    apply afa_branch_some_of_iso M hM ρ G k ℓ D Nst J Qs back pre j hj hOK
    obtain ⟨A, hA⟩ := hne
    refine ⟨A, hA, fun A' _ hne' => absurd ?_ hne'⟩
    ext i
    exact absurd i.isLt (by omega)
  · set R := 4 * J.n with hRdef
    have hRR : R - 1 + 1 = R := by omega
    have hcastR : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by exact_mod_cast hRR
    have hcastR' : ((R - 1 + 1 : ℕ) : ℝ) = (R : ℝ) := by rw [hRR]
    have hI := hiso (J.n + J.n) (R - 1 + 1) _ (by omega) hne
    rw [hcastR'] at hI
    refine ⟨∑ i, afaRepAddr pre J.n i + R + 1, fun T hT => ?_⟩
    have haT : ∀ i, afaRepAddr pre J.n i < T := fun i => by
      have h1 : afaRepAddr pre J.n i ≤ ∑ i', afaRepAddr pre J.n i' :=
        Finset.single_le_sum (f := fun i' => afaRepAddr pre J.n i') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    have hnT : R - 1 < T := by omega
    have hcells := afa_tapeProb_cells (T := T) (afaRepAddr pre J.n) (afa_repAddr_inj pre J.n)
      haT hnT
      (univ.filter (fun w : Fin (J.n + J.n) → Fin (R - 1 + 1) =>
        ∃ A ∈ ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
          (fun p : Finset (Fin J.n) × Finset (Fin J.n) => J.InFj Qs (k - D.card) j p.1 p.2)).image
            (fun p : Finset (Fin J.n) × Finset (Fin J.n) => afaEnc J p.1 p.2),
          ∀ A' ∈ ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
            (fun p : Finset (Fin J.n) × Finset (Fin J.n) => J.InFj Qs (k - D.card) j p.1 p.2)).image
              (fun p : Finset (Fin J.n) × Finset (Fin J.n) => afaEnc J p.1 p.2),
            A' ≠ A → isoWeight w A < isoWeight w A'))
    rw [hcastR] at hcells
    have hB := afa_bernoulli J.n hn
    rw [← hRdef] at hB
    refine le_trans hB (le_trans hI (le_trans (le_of_eq hcells.symm)
      (rnd_tapeProb_mono T _ _ (fun ρ hρ => ?_))))
    have hiso' := (Finset.mem_filter.mp hρ).2
    exact afa_branch_some_of_iso M hM ρ G k ℓ D Nst J Qs back pre j hj hOK hiso'

/-- A branch reads only the cells at the addresses `addr (pre ++ _)`. -/
theorem afa_branch_local (M : Model DelOps ℕ) {T : ℕ} (G : Graph) (k ℓ : ℕ)
    (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ) (ρ ρ' : Tape T)
    (h : ∀ l n, readTape ρ (addr (pre ++ l)) n = readTape ρ' (addr (pre ++ l)) n) :
    (afdBranch G k ℓ D Nst J Qs back pre).eval (withTape M ρ) =
      (afdBranch G k ℓ D Nst J Qs back pre).eval (withTape M ρ') := by
  have hW : ∀ b : ℕ, afaW M ρ (pre ++ [b]) (4 * J.n) J.n = afaW M ρ' (pre ++ [b]) (4 * J.n) J.n := by
    intro b
    funext v
    rw [afa_W_eq, afa_W_eq]
    have hh := h [b, v.val] (4 * J.n - 1)
    simp only [List.append_assoc, List.singleton_append]
    rw [hh]
  have hU : ∀ k' ws wm jt, afaUs M ρ Nst J Qs k' ws wm jt = afaUs M ρ' Nst J Qs k' ws wm jt := by
    intro k' ws wm jt
    unfold afaUs
    exact cr_tape M ρ _ _ _ ρ' _ _
  have hU' : afaUs M ρ Nst J Qs = afaUs M ρ' Nst J Qs := by
    funext k' ws wm jt
    exact hU k' ws wm jt
  rw [afa_branch_eval, afa_branch_eval, hW 0, hW 1, hU']

/-! ## The branch phase of a tuple -/

/-- The shortened graph of a tuple `(D, B)`. -/
noncomputable def afaShort (G : Graph) (D B : Finset (Fin G.n)) :
    ShortState (Fin G.n) (Fin G.m) :=
  shortenOf B (ShortState.ofSet G.toM (univ \ D))

/-- The budget `h = k' + |B| + ℓ`. -/
def afaHh (k ℓ : ℕ) {n : ℕ} (D B : Finset (Fin n)) : ℕ := k - D.card + B.card + ℓ

/-- The families over the symbols of the shortened graph. -/
abbrev afaFT (G : Graph) (D B : Finset (Fin G.n)) : Type :=
  Finset (Finset (FSym (Fin G.n) {e // e ∈ (afaShort G D B).edges}))

/-- The family `F(Ĥ, B)`. -/
noncomputable def afaFam (G : Graph) (D B : Finset (Fin G.n)) : afaFT G D B :=
  (afaShort G D B).toM.family (afaShort G D B).verts B

/-- The sparsified families (the answer of the `sparsify` query). -/
noncomputable def afaFams (M : Model DelOps ℕ) (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) :
    List (afaFT G D B) :=
  M.evalQuery (DelOps.sparsify (afaFam G D B) (afaHh k ℓ D B) (2 * Nat.log 2 (afdQ (k + ℓ))))

/-- The kept families (at most `Δ h` sets). -/
noncomputable def afaKept (M : Model DelOps ℕ) (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) :
    List (afaFT G D B) :=
  (afaFams M G k ℓ D B).filter (fun F' => F'.card ≤ 6 ^ 8 * afdQ (k + ℓ) ^ 16 * afaHh k ℓ D B)

/-- `V(G')` of a kept family. -/
noncomputable def afaX (G : Graph) (D B : Finset (Fin G.n)) (F' : afaFT G D B) :
    Finset (Fin G.n) :=
  (afaShort G D B).toM.vertsG' (afaShort G D B).verts B F'

/-- The multigraph `G'` of a kept family. -/
noncomputable def afaGp (G : Graph) (D B : Finset (Fin G.n)) (F' : afaFT G D B) :=
  (afaShort G D B).toM.G' (afaShort G D B).verts B F'

/-- The renumbered branch graph `J`. -/
noncomputable def afaJ (G : Graph) (D B : Finset (Fin G.n)) (F' : afaFT G D B) : Graph :=
  (afaGp G D B F').toGraph (afaX G D B F')

/-- The renumbered sets `Q'`. -/
noncomputable def afaQs (G : Graph) (D B : Finset (Fin G.n)) (F' : afaFT G D B) :
    List (Finset (Fin (afaJ G D B F').n)) :=
  (MGraph.Qp B F').toList.map (toLocal (afaX G D B F'))

/-- The branch of a kept family. -/
noncomputable def afaBranch (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) (F' : afaFT G D B)
    (pre : List ℕ) : Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) :=
  afdBranchOf G k ℓ D (afdNStar (k + ℓ) (afdQ (k + ℓ)))
    (afaGp G D B F') (afaX G D B F') (MGraph.Qp B F') pre

open Classical in
/-- The phase of `afdOneTrial` after a tuple `(D, B)`. -/
noncomputable def afaPhase (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) (pre : List ℕ) :
    Prog (WithCoins DelOps) (Option (Finset (Fin G.n))) := do
  detQ (DelOps.step G)
  let k' := k - D.card
  let t := shortenOf B (ShortState.ofSet G.toM (univ \ D))
  let h := k' + B.card + ℓ
  let fams ← detQ (DelOps.sparsify (t.toM.family t.verts B) h (2 * Nat.log 2 (afdQ (k + ℓ))))
  let kept := fams.filter (fun F' => F'.card ≤ 6 ^ 8 * afdQ (k + ℓ) ^ 16 * h)
  firstSome ((List.range kept.length).zip kept) (fun bF =>
    afdBranchOf G k ℓ D (afdNStar (k + ℓ) (afdQ (k + ℓ)))
      (t.toM.G' t.verts B bF.2) (t.toM.vertsG' t.verts B bF.2) (MGraph.Qp B bF.2)
      (pre ++ [1, bF.1]))

/-- A trial is the structural trial followed by the phase. -/
theorem afa_trial_eq (G : Graph) (k ℓ : ℕ) (A0 : Finset (Fin G.n)) (pre : List ℕ) :
    afdOneTrial G k ℓ A0 pre = (do
      let res ← structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
        (fun D => G.toM.excess (univ \ D) ≤ ℓ) (pre ++ [0])
      match res with
      | .fail => pure none
      | .sol D => pure (some D)
      | .tuple D B => afaPhase G k ℓ D B pre) := rfl

/-- The phase evaluates as `firstSome` over the kept families.
Proof: `simp only [afaPhase, Prog.eval_bind]`; `rfl`. -/
theorem afa_phase_eval (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (pre : List ℕ) :
    (afaPhase G k ℓ D B pre).eval (withTape M ρ) =
      (firstSome ((List.range (afaKept M G k ℓ D B).length).zip (afaKept M G k ℓ D B))
        (fun bF => afaBranch G k ℓ D B bF.2 (pre ++ [1, bF.1]))).eval (withTape M ρ) := by
  simp only [afaPhase, Prog.eval_bind]
  rfl

/-- The cost of the phase.
Proof: `simp only [afaPhase, Prog.time_bind, Prog.time_lift]`; `rfl`. -/
theorem afa_phase_time (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (pre : List ℕ) :
    (afaPhase G k ℓ D B pre).time (withTape M ρ) =
      M.cost (DelOps.step G) +
        M.cost (DelOps.sparsify (afaFam G D B) (afaHh k ℓ D B) (2 * Nat.log 2 (afdQ (k + ℓ)))) +
      (firstSome ((List.range (afaKept M G k ℓ D B).length).zip (afaKept M G k ℓ D B))
        (fun bF => afaBranch G k ℓ D B bF.2 (pre ++ [1, bF.1]))).time (withTape M ρ) := by
  simp only [afaPhase, Prog.time_bind, Prog.time_lift]
  exact (add_assoc _ _ _).symm

/-- A branch of a kept family is `afdBranch` on the renumbered graph. -/
theorem afa_branch_eq (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) (F' : afaFT G D B)
    (pre : List ℕ) :
    afaBranch G k ℓ D B F' pre =
      afdBranch G k ℓ D (afdNStar (k + ℓ) (afdQ (k + ℓ))) (afaJ G D B F') (afaQs G D B F')
        (fromLocal (afaX G D B F')) pre := rfl

/-- The properties of a tuple returned by the structural trial
(`Proved.afd_trial`, first part). -/
def afaTupleOK (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) : Prop :=
  D.card < k ∧ B ⊆ univ \ D ∧ B.card ≤ 7 * afdQ (k + ℓ) * (k + ℓ) ∧
    G.toM.InPi 0 ((univ \ D) \ B) ∧
    ∀ w ∈ (univ \ D) \ B,
      (G.toM.edgesBetween (G.toM.compVerts ((univ \ D) \ B) w) B).card ≤ afdQ (k + ℓ) + 1

/-- The shortened state is reached by shortening steps and is reduced.
Proof: `unfold afaShort shortenOf`; `Classical.epsilon_spec` with
`ShortState.Proved.exists_reduced`. -/
theorem afa_short_spec (G : Graph) (D B : Finset (Fin G.n)) :
    Relation.ReflTransGen (ShortState.ShortStep B) (ShortState.ofSet G.toM (univ \ D))
      (afaShort G D B) ∧ ShortState.Reduced B (afaShort G D B) := by
  unfold afaShort shortenOf
  exact Classical.epsilon_spec (ShortState.Proved.exists_reduced B _)

/-- `B` survives shortening.
Proof: `Relation.ReflTransGen.head_induction_on`/`induction` along
`afa_short_spec.1` with `ShortState.Proved.ShortStep.subset`; start from
`hB` (`(ofSet …).verts = univ \ D`, `rfl`). -/
theorem afa_short_B_sub (G : Graph) (D B : Finset (Fin G.n)) (hB : B ⊆ univ \ D) :
    B ⊆ (afaShort G D B).verts := by
  have hst := (afa_short_spec G D B).1
  have key : ∀ s t : ShortState (Fin G.n) (Fin G.m), Relation.ReflTransGen (ShortState.ShortStep B) s t →
      B ⊆ s.verts → B ⊆ t.verts := by
    intro s t hst hs
    induction hst with
    | refl => exact hs
    | tail _ hstep ih => exact ShortState.Proved.ShortStep.subset hstep ih
  exact key _ _ hst hB

-- proof of `afa_short_forest` by claude-haiku (fallback, compile round 2)
/-- `Ĥ - B` is a forest.
Proof: `ShortState.Proved.shortening_pi 0` (`ShortState.Proved.ofSet_wf`,
`hB`, `ShortState.Proved.ofSet_inPi` with `(univ \ D) \ B ⊆ univ \ D`,
`afa_short_spec`). -/
theorem afa_short_forest (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n))
    (hok : afaTupleOK G k ℓ D B) :
    (afaShort G D B).toM.InPi 0 ((afaShort G D B).verts \ B) := by
  obtain ⟨-, hBsub, -, hpi, -⟩ := hok
  have hwf : (ShortState.ofSet G.toM (univ \ D)).WF :=
    ShortState.Proved.ofSet_wf (G := G.toM) (U := univ \ D)
  have hsub : (univ \ D) \ B ⊆ univ \ D := Finset.sdiff_subset
  have hpi0 : (ShortState.ofSet G.toM (univ \ D)).toM.InPi 0
      ((ShortState.ofSet G.toM (univ \ D)).verts \ B) :=
    (ShortState.Proved.ofSet_inPi (G := G.toM) (U := univ \ D) 0 hsub).2 hpi
  exact ShortState.Proved.shortening_pi 0 B hwf hBsub hpi0 (afa_short_spec G D B).1

-- proof of `afa_short_comp` by claude-haiku (fallback, compile round 4)
/-- Every outside tree of `Ĥ` has at most `4q - 1` vertices and at most `q + 1`
attachment edges.
Proof: attachments: `ShortState.Proved.shortening_att 0` gives `w` with at most
the attachments of the outside component of `w` in `H = G - D`; that is
`G`'s by `ShortState.Proved.ofSet_compVerts` and
`ShortState.Proved.ofSet_edgesBetween_card` (`ShortState.outComp`), `≤ q + 1`
by `hok`. Vertices: `ShortState.Proved.shortening_size` (with
`ShortStep.wf` along the steps, `afa_short_spec.2`) gives
`|T| ≤ max 1 (4p + 5e - 5)` with `e ≤ 0` (forest, `afa_short_forest`,
`MGraph.famInPi_comp_bound`), `p ≤ q + 1`, `q ≥ 32`; `omega`. -/
theorem afa_short_comp (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n))
    (hok : afaTupleOK G k ℓ D B) (v : Fin G.n) (hv : v ∈ (afaShort G D B).verts \ B) :
    ((afaShort G D B).outComp B v).card + 1 ≤ 4 * afdQ (k + ℓ) ∧
      ((afaShort G D B).toM.edgesBetween ((afaShort G D B).outComp B v) B).card ≤
        afdQ (k + ℓ) + 1 := by
  obtain ⟨-, hBsub, -, hpi, hqw⟩ := hok
  have hwf0 : (ShortState.ofSet G.toM (univ \ D)).WF :=
    ShortState.Proved.ofSet_wf (G := G.toM) (U := univ \ D)
  have hsub : (univ \ D) \ B ⊆ univ \ D := Finset.sdiff_subset
  have hpi0 : (ShortState.ofSet G.toM (univ \ D)).toM.InPi 0
      ((ShortState.ofSet G.toM (univ \ D)).verts \ B) :=
    (ShortState.Proved.ofSet_inPi (G := G.toM) (U := univ \ D) 0 hsub).2 hpi
  have hst := (afa_short_spec G D B).1
  have hred := (afa_short_spec G D B).2
  obtain ⟨hwfT, -, hpiT⟩ := ShortState.short_multi_inv 0 B hst hwf0 hBsub hpi0
  obtain ⟨-, hsz⟩ := ShortState.Proved.shortening_size B hwfT hred v hv
  obtain ⟨w, hw, hwle⟩ := (ShortState.Proved.shortening_att 0 B hwf0 hBsub hpi0 hst) v hv
  have hC : (ShortState.ofSet G.toM (univ \ D)).outComp B w ⊆ univ \ D := by
    classical
    unfold ShortState.outComp
    exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hE := ShortState.Proved.ofSet_edgesBetween_card (G := G.toM) (U := univ \ D) hC hBsub
  open Classical in
  have hX : (ShortState.ofSet G.toM (univ \ D)).outComp B w =
      G.toM.compVerts ((univ \ D) \ B) w :=
    ShortState.Proved.ofSet_compVerts (G := G.toM) (U := univ \ D) hsub w
  rw [hE, hX] at hwle
  have he : ((afaShort G D B).toM.edgesBetween ((afaShort G D B).outComp B v) B).card ≤
      afdQ (k + ℓ) + 1 := le_trans hwle (hqw w hw)
  refine ⟨?_, he⟩
  have hx : ((afaShort G D B).toM.compEdges ((afaShort G D B).verts \ B) v).card + 1 ≤
      ((afaShort G D B).outComp B v).card := by
    have h0 := hpiT v hv
    rw [add_zero] at h0
    exact h0
  have he' : (((afaShort G D B).toM.edgesBetween ((afaShort G D B).outComp B v) B).card : ℤ)
      ≤ (afdQ (k + ℓ) : ℤ) + 1 := by
    exact_mod_cast he
  have hx' : (((afaShort G D B).toM.compEdges ((afaShort G D B).verts \ B) v).card : ℤ) + 1 ≤
      (((afaShort G D B).outComp B v).card : ℤ) := by
    exact_mod_cast hx
  have hlin : 4 * (((afaShort G D B).toM.edgesBetween ((afaShort G D B).outComp B v) B).card : ℤ)
      + 5 * ((((afaShort G D B).toM.compEdges ((afaShort G D B).verts \ B) v).card : ℤ)
        - (((afaShort G D B).outComp B v).card : ℤ) + 1) - 5 ≤ 4 * (afdQ (k + ℓ) : ℤ) - 1 := by
    linarith
  have key := le_trans hsz (max_le_max (le_refl (1 : ℤ)) hlin)
  have hq1 : 1 ≤ afdQ (k + ℓ) := by
    unfold afdQ
    exact Nat.one_le_two_pow
  rcases le_max_iff.mp key with h | h <;> omega

-- proof of `afa_fams_spec` by claude-haiku (fallback, compile round 1)
/-- The sparsification output meets its specification.
Proof: `hM.sparsify_spec` (via `AFDAdmissible.toCoreAdmissible`) with
`j = 2 log₂ q ≥ 10 ≥ 2` (`afa_log_afdQ`, `afdLogQ ≥ 5` from `logQ`'s `max 5`)
and `MGraph.Proved.family_form`. -/
theorem afa_fams_spec (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) :
    SparsifyOut (afaFam G D B) (afaHh k ℓ D B) (2 * Nat.log 2 (afdQ (k + ℓ)))
      (afaFams M G k ℓ D B) := by
  have hq := aft_afdQ_ge (k + ℓ)
  have hlog : 1 ≤ Nat.log 2 (afdQ (k + ℓ)) :=
    Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hcard : ∀ A ∈ afaFam G D B, A.card ≤ 3 := fun A hA =>
    (MGraph.Proved.family_form (afaShort G D B).toM (afaShort G D B).verts B A hA).1
  exact hM.toCoreAdmissible.sparsify_spec _ _ _ _ (by omega) hcard

/-- A kept family is a sparsified family with at most `Δ h` sets.
Proof: `unfold afaKept`; `List.mem_filter`, `decide_eq_true_iff`. -/
theorem afa_kept_mem (M : Model DelOps ℕ) (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n))
    (F' : afaFT G D B) (hF : F' ∈ afaKept M G k ℓ D B) :
    F' ∈ afaFams M G k ℓ D B ∧ F'.card ≤ 6 ^ 8 * afdQ (k + ℓ) ^ 16 * afaHh k ℓ D B := by
  unfold afaKept at hF
  simpa using hF

-- proof of `afa_h_le` by claude-haiku (fallback, compile round 1)
/-- `h ≤ 8qκ` for a tuple.
Proof: `unfold afaHh`; `k - |D| ≤ k`, `|B| ≤ 7qκ` (`hok`), `q ≥ 1`
(`aft_afdQ_ge`); `nlinarith`. -/
theorem afa_h_le (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) :
    afaHh k ℓ D B ≤ 8 * afdQ (k + ℓ) * (k + ℓ) := by
  unfold afaHh
  unfold afaTupleOK at hok
  have hB := hok.2.2.1
  have hq := aft_afdQ_ge (k + ℓ)
  have h1 : k + ℓ ≤ afdQ (k + ℓ) * (k + ℓ) := by nlinarith
  have h4 := Nat.add_le_add_right (Nat.add_le_add (Nat.sub_le k D.card) hB) ℓ
  nlinarith [h4, h1]

/-- `σ κ q^{18}`, the size bound of a branch. -/
noncomputable def afaZ (κ : ℕ) : ℕ := afdSigma * κ * afdQ κ ^ 18

/-- `n* = 3σκq^{18} + 2 · 6^8 q^{16} · 8qκ`. -/
theorem afa_NStar_eq (κ : ℕ) :
    afdNStar κ (afdQ κ) = 3 * afaZ κ + 2 * (6 ^ 8 * afdQ κ ^ 16) * (8 * afdQ κ * κ) := by
  unfold afdNStar afaZ afdSigma
  ring

-- proof of `afa_J_size` by claude-haiku (fallback, compile round 3)
/-- A kept branch has at most `σ κ q^{18}` vertices and edges.
Proof: `(afaJ …).n = |V(G')|` and `(afaJ …).m = |E(G'[V(G')])|` (`rfl`);
`afa_G'_size_le` with `q` (`afa_short_forest`; the per-tree bounds from
`afa_short_comp`, a kept component being `outComp B v` by
`MGraph.famMem_outComps`, `Finset.filter_subset`);
`MGraph.Proved.family_kept_card` (with `afa_short_B_sub`, the `S4` part of
`afa_fams_spec`) bounds kept core plus kept components by `|F'| ≤ Δh`
(`afa_kept_mem`); `|B| ≤ 7qκ`, `h ≤ 8qκ` (`afa_h_le`); then
`7qκ + 9q · 6^8 q^{16} · 8qκ ≤ σ κ q^{18}` (`q ≥ 1`, `nlinarith`/`gcongr`). -/
theorem afa_J_size (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) (F' : afaFT G D B)
    (hF : F' ∈ afaKept M G k ℓ D B) :
    (afaJ G D B F').n + (afaJ G D B F').m ≤ afaZ (k + ℓ) := by
  have hfs := afa_fams_spec M hM G k ℓ D B
  have hBU := afa_short_B_sub G D B hok.2.1
  have hB0 := afa_short_forest G k ℓ D B hok
  have hmem := afa_kept_mem M G k ℓ D B F' hF
  have hkc := MGraph.Proved.family_kept_card (afaShort G D B).toM 0 (afaShort G D B).verts B
    hBU hB0 F' (fun A hA => hfs.2.2.2.2 F' hmem.1 A hA)
  have hh := afa_h_le G k ℓ D B hok
  have hF3 : F'.card ≤ 6 ^ 8 * afdQ (k + ℓ) ^ 16 * (8 * afdQ (k + ℓ) * (k + ℓ)) :=
    le_trans hmem.2 (by gcongr)
  have hq := aft_afdQ_ge (k + ℓ)
  have hT : ∀ T ∈ (afaShort G D B).toM.keptComps (afaShort G D B).verts B F',
      T.card + 1 ≤ 4 * afdQ (k + ℓ) ∧
        ((afaShort G D B).toM.edgesBetween T B).card ≤ afdQ (k + ℓ) + 1 := by
    intro T hT'
    unfold MGraph.keptComps MGraph.outComps at hT'
    rw [Finset.mem_filter, Finset.mem_image] at hT'
    obtain ⟨⟨v, hv, rfl⟩, -⟩ := hT'
    exact afa_short_comp G k ℓ D B hok v hv
  have hG := afa_G'_size_le (afaShort G D B).toM (afaShort G D B).verts B F' (afdQ (k + ℓ))
    (by omega) hB0 hT
  have h1 : ((afaShort G D B).toM.keptCore B F').card +
      ((afaShort G D B).toM.keptComps (afaShort G D B).verts B F').card ≤ F'.card := by
    omega
  have h2 := Nat.mul_le_mul_left (9 * afdQ (k + ℓ)) h1
  have h3 := Nat.mul_le_mul_left (9 * afdQ (k + ℓ)) hF3
  have h4 : 9 * afdQ (k + ℓ) * (6 ^ 8 * afdQ (k + ℓ) ^ 16 * (8 * afdQ (k + ℓ) * (k + ℓ))) =
      72 * 6 ^ 8 * (k + ℓ) * afdQ (k + ℓ) ^ 18 := by ring
  have hB' : afdQ (k + ℓ) ≤ afdQ (k + ℓ) ^ 18 := Nat.le_self_pow (by norm_num) _
  have h5 : 7 * afdQ (k + ℓ) * (k + ℓ) ≤ 7 * (k + ℓ) * afdQ (k + ℓ) ^ 18 := by
    nlinarith
  have hBc := hok.2.2.1
  unfold afaJ
  show (afaX G D B F').card + ((afaGp G D B F').edgesIn (afaX G D B F')).card ≤ afaZ (k + ℓ)
  unfold afaZ afdSigma
  unfold afaX afaGp
  nlinarith [hG, h2, h3, h4, h5, hBc]

-- proof of `afa_Qs_length` by claude-haiku (fallback, compile round 3)
/-- A kept branch has at most `n*` sets in `Q'`.
Proof: `unfold afaQs`; `List.length_map`, `Finset.length_toList`;
`MGraph.Proved.family_kept_card` gives `|Q'| ≤ |F'| ≤ Δh ≤ 6^8 q^{16} 8qκ`
(`afa_kept_mem`, `afa_h_le`) `≤ σ κ q^{18} log₂(2R)` (`afdLog_pos`, `q ≥ 1`). -/
theorem afa_Qs_length (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) (F' : afaFT G D B)
    (hF : F' ∈ afaKept M G k ℓ D B) :
    (afaQs G D B F').length ≤ 6 ^ 8 * afdQ (k + ℓ) ^ 16 * (8 * afdQ (k + ℓ) * (k + ℓ)) := by
  have hfs := afa_fams_spec M hM G k ℓ D B
  have hBU := afa_short_B_sub G D B hok.2.1
  have hB0 := afa_short_forest G k ℓ D B hok
  have hmem := afa_kept_mem M G k ℓ D B F' hF
  have hkc := MGraph.Proved.family_kept_card (afaShort G D B).toM 0 (afaShort G D B).verts B
    hBU hB0 F' (fun A hA => hfs.2.2.2.2 F' hmem.1 A hA)
  have hh := afa_h_le G k ℓ D B hok
  have hF3 : F'.card ≤ 6 ^ 8 * afdQ (k + ℓ) ^ 16 * (8 * afdQ (k + ℓ) * (k + ℓ)) :=
    le_trans hmem.2 (by gcongr)
  have hlen : (afaQs G D B F').length = (MGraph.Qp B F').card :=
    (List.length_map _).trans (Finset.length_toList _)
  rw [hlen]
  have hQ : (MGraph.Qp B F').card ≤ F'.card := by omega
  exact le_trans hQ hF3

-- proof of `afa_Qs_card` by claude-haiku (fallback, compile round 1)
/-- The sets of `Q'` have at most two vertices.
Proof: `unfold afaQs`; `List.mem_map`; `afa_toLocal_card_le` and
`MGraph.Proved.family_Qp_card` (the `S4` part of `afa_fams_spec`,
`afa_kept_mem`). -/
theorem afa_Qs_card (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (F' : afaFT G D B) (hF : F' ∈ afaKept M G k ℓ D B) :
    ∀ q ∈ afaQs G D B F', q.card ≤ 2 := by
  intro q hq
  unfold afaQs at hq
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hq
  have hfs := afa_fams_spec M hM G k ℓ D B
  have hsub : ∀ A ∈ F', ∃ A₀ ∈ afaFam G D B, A ⊆ A₀ := fun A hA =>
    hfs.2.2.2.2 F' (afa_kept_mem M G k ℓ D B F' hF).1 A hA
  have hQ := MGraph.Proved.family_Qp_card (afaShort G D B).toM (afaShort G D B).verts B F' hsub
    Y (Finset.mem_toList.mp hY)
  have h1 : (toLocal (afaX G D B F') Y).card ≤ Y.card := by
    unfold toLocal
    refine Finset.card_image_le.trans ?_
    apply Finset.card_le_card_of_injOn (fun v => v.1)
    · intro a ha
      exact (Finset.mem_filter.1 ha).2
    · intro a _ b _ h
      exact Subtype.ext h
  exact le_trans h1 hQ

theorem afa_lift_excess_sdsd {α : Type} [Fintype α] [DecidableEq α] (X : Finset α) :
    (Finset.univ \ (Finset.univ \ X) : Finset α) = X := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]

-- proof of `afa_lift_excess` by claude-haiku (fallback, compile round 5)
/-- Lifting the excess from a branch back to `G`: for `X ⊆ V(J)` whose
complement meets every set of `Q'`, `ex(G - (S' ∪ D)) = ex(J[X])` with
`S' = fromLocal (V(J) \ X)`.
Proof: `afa_toGraph_excess` (`univ \ (univ \ X) = X`) gives
`ex(G'[V(G') \ S'])`; `MGraph.Proved.family_lift_excess` (`afa_short_B_sub`,
`afa_short_forest`, `S4` and `S3` of `afa_fams_spec`, `afa_fromLocal_subset`,
`S'` meets `Q'` by `afa_toLocal_meets`) gives `ex(Ĥ - S')`;
`ShortState.Proved.shortening_lift_excess` (`S' ⊆ V(G') ⊆ V(Ĥ)` by
`MGraph.Proved.family_restrict`) gives `ex(H - S')`;
`ShortState.Proved.ofSet_excess` gives `G.toM.excess ((univ \ D) \ S')`, and
`(univ \ D) \ S' = univ \ (S' ∪ D)`. -/
theorem afa_lift_excess (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) (F' : afaFT G D B)
    (hF : F' ∈ afaKept M G k ℓ D B) (X : Finset (Fin (afaJ G D B F').n))
    (hQ : ∀ q ∈ afaQs G D B F', ∃ v ∈ q, v ∉ X) :
    G.toM.excess (univ \ (fromLocal (afaX G D B F') (univ \ X) ∪ D)) =
      (afaJ G D B F').toM.excess X := by
  have hfs := afa_fams_spec M hM G k ℓ D B
  have hmem : F' ∈ afaFams M G k ℓ D B := (afa_kept_mem M G k ℓ D B F' hF).1
  have hBU := afa_short_B_sub G D B hok.2.1
  have hB0 := afa_short_forest G k ℓ D B hok
  have hsub1 : fromLocal (afaX G D B F') (univ \ X) ⊆ afaX G D B F' := by
    intro v hv
    unfold fromLocal at hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact ((afaX G D B F').equivFin.symm i).2
  have hmeet : ∀ Q ∈ MGraph.Qp B F', ∃ v ∈ Q, v ∈ fromLocal (afaX G D B F') (univ \ X) := by
    intro Q hQ'
    obtain ⟨v, hv, hvX⟩ := hQ (toLocal (afaX G D B F') Q)
      (List.mem_map_of_mem (Finset.mem_toList.mpr hQ'))
    unfold toLocal at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨w.1, (Finset.mem_filter.mp hw).2, ?_⟩
    unfold fromLocal
    exact Finset.mem_image.mpr ⟨(afaX G D B F').equivFin w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvX⟩, by simp⟩
  set S' := fromLocal (afaX G D B F') (univ \ X) with hS'
  have hJ : (afaJ G D B F').toM.excess X =
      (afaGp G D B F').excess (afaX G D B F' \ S') := by
    have h := afa_toGraph_excess (afaGp G D B F') (afaX G D B F') (univ \ X)
    have e := afa_lift_excess_sdsd (α := Fin (afaX G D B F').card) X
    exact (congrArg (fun Y : Finset (Fin (afaX G D B F').card) =>
      ((afaGp G D B F').toGraph (afaX G D B F')).toM.excess Y) e).symm.trans h
  have hT : (afaShort G D B).toM.excess ((afaShort G D B).verts \ S') =
      (afaGp G D B F').excess (afaX G D B F' \ S') :=
    MGraph.Proved.family_lift_excess (afaShort G D B).toM (afaShort G D B).verts B hBU hB0 F'
      (fun A hA => hfs.2.2.2.2 F' hmem A hA) (fun X hX => hfs.2.2.2.1 F' hmem X hX)
      S' hsub1 hmeet
  have hsub3 : S' ⊆ (afaShort G D B).verts :=
    hsub1.trans (MGraph.Proved.family_restrict (afaShort G D B).toM 0 (afaShort G D B).verts B
      hBU hB0 F' (fun A hA => hfs.2.2.2.2 F' hmem A hA) S').1
  have hforest : (ShortState.ofSet G.toM (univ \ D)).toM.InPi 0
      ((ShortState.ofSet G.toM (univ \ D)).verts \ B) :=
    (ShortState.Proved.ofSet_inPi G.toM (univ \ D) 0 Finset.sdiff_subset).2 hok.2.2.2.1
  have hlift := ShortState.Proved.shortening_lift_excess B
    (ShortState.Proved.ofSet_wf G.toM (univ \ D)) hok.2.1 hforest (afa_short_spec G D B).1 S' hsub3
  have hfin : (ShortState.ofSet G.toM (univ \ D)).toM.excess ((univ \ D) \ S') =
      G.toM.excess ((univ \ D) \ S') :=
    ShortState.Proved.ofSet_excess G.toM (univ \ D) Finset.sdiff_subset
  have hlift' : G.toM.excess ((univ \ D) \ S') = (afaShort G D B).toM.excess ((afaShort G D B).verts \ S') := by
    rw [← hfin]
    exact hlift
  have hset : (univ \ D) \ S' = univ \ (S' ∪ D) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  rw [hJ, ← hT, ← hlift', hset]

-- proof of `afa_kept_repOK` by claude-haiku (fallback, compile round 3)
/-- Kept branches are valid: `Q'` has small sets, and every pair of `F_j`
(`j ≤ ℓ`) lifts to a solution.
Proof: `afa_Qs_card`. For `(X, M) ∈ F_j`: `|S' ∪ D| ≤ |V \ X| + |D| ≤ k' + |D| = k`
(`afa_fromLocal_card`, `card_union_le`, `hok.1`); `ex(G - (S' ∪ D)) = ex(J[X])`
(`afa_lift_excess` with the admissibility part of `InFj`) `≤ j ≤ ℓ`
(`MGraph.markers_exists` (→) with the marker part of `InFj`). -/
theorem afa_kept_repOK (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) (F' : afaFT G D B)
    (hF : F' ∈ afaKept M G k ℓ D B) :
    afaRepOK G k ℓ D (afaJ G D B F') (afaQs G D B F') (fromLocal (afaX G D B F')) := by
  unfold afaRepOK
  refine ⟨fun q hq => afa_Qs_card M hM G k ℓ D B F' hF q hq, ?_⟩
  intro j X' M' hj hin
  obtain ⟨⟨hMX, hcard, hQ⟩, hmeet, hcount⟩ := hin
  have hcard' : ((univ \ X' : Finset (Fin (afaX G D B F').card))).card ≤ k - D.card := hcard
  have hL := afa_lift_excess M hM G k ℓ D B hok F' hF X' hQ
  have hex := ((MGraph.markers_exists (afaJ G D B F').toM X' j).mp ⟨M', hMX, hmeet, hcount⟩).1
  have hexl : (afaJ G D B F').toM.excess X' ≤ (ℓ : ℤ) := le_trans hex (by exact_mod_cast hj)
  refine ⟨?_, ?_⟩
  · have hD := hok.1
    calc (fromLocal (afaX G D B F') (univ \ X') ∪ D).card
        ≤ (fromLocal (afaX G D B F') (univ \ X')).card + D.card := Finset.card_union_le _ _
      _ = (univ \ X' : Finset (Fin (afaX G D B F').card)).card + D.card := by
          rw [afa_fromLocal_card]
      _ ≤ (k - D.card) + D.card := Nat.add_le_add_right hcard' _
      _ = k := Nat.sub_add_cancel hD.le
  · exact le_trans (le_of_eq hL) hexl

-- proof of `afa_feas_shat` by claude-haiku (fallback, compile round 1)
/-- A solution `S₀ ⊇ D` gives `Ŝ ⊆ V(Ĥ)` with `|Ŝ| ≤ k - |D|` and
`ex(Ĥ - Ŝ) ≤ ℓ`.
Proof: `ShortState.Proved.shortening_project 0` with `S = S₀ \ D`
(`ofSet_wf`, `afa_short_B_sub`'s hypotheses, `ofSet_inPi`); `|S₀ \ D| = |S₀| - |D|`
(`card_sdiff`) `≤ k - |D|`; `ex(H - (S₀ \ D)) = ex(G - S₀)` by
`ShortState.Proved.ofSet_excess` and `(univ \ D) \ (S₀ \ D) = univ \ S₀`. -/
theorem afa_feas_shat (G : Graph) (k ℓ : ℕ) (D B S0 : Finset (Fin G.n))
    (hok : afaTupleOK G k ℓ D B) (hS0 : G.IsAFDSol k ℓ S0) (hDS : D ⊆ S0) :
    ∃ Shat ⊆ (afaShort G D B).verts, Shat.card ≤ k - D.card ∧
      (afaShort G D B).toM.excess ((afaShort G D B).verts \ Shat) ≤ ℓ := by
  have hS0c : S0.card ≤ k := hS0.1
  have hforest : (ShortState.ofSet G.toM (univ \ D)).toM.InPi 0
      ((ShortState.ofSet G.toM (univ \ D)).verts \ B) :=
    (ShortState.Proved.ofSet_inPi G.toM (univ \ D) 0 Finset.sdiff_subset).2 hok.2.2.2.1
  obtain ⟨Shat, hShat, hcard, -, hex⟩ := ShortState.Proved.shortening_project 0 B
    (ShortState.Proved.ofSet_wf G.toM (univ \ D)) hok.2.1 hforest (afa_short_spec G D B).1 (S0 \ D)
  have hc : (S0 \ D).card + D.card = S0.card := Finset.card_sdiff_add_card_eq_card hDS
  have hfin : (ShortState.ofSet G.toM (univ \ D)).toM.excess ((univ \ D) \ (S0 \ D)) =
      G.toM.excess ((univ \ D) \ (S0 \ D)) :=
    ShortState.Proved.ofSet_excess G.toM (univ \ D) Finset.sdiff_subset
  have hset : (univ \ D) \ (S0 \ D) = univ \ S0 := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hD : v ∈ D
    · have hS := hDS hD
      simp [hD, hS]
    · tauto
  refine ⟨Shat, hShat, by omega, ?_⟩
  have hv : (ShortState.ofSet G.toM (univ \ D)).toM.excess
      ((ShortState.ofSet G.toM (univ \ D)).verts \ (S0 \ D)) = G.toM.excess (univ \ S0) := by
    show (ShortState.ofSet G.toM (univ \ D)).toM.excess ((univ \ D) \ (S0 \ D)) = _
    rw [hfin, hset]
  calc (afaShort G D B).toM.excess ((afaShort G D B).verts \ Shat)
      ≤ (ShortState.ofSet G.toM (univ \ D)).toM.excess
        ((ShortState.ofSet G.toM (univ \ D)).verts \ (S0 \ D)) := hex
    _ = G.toM.excess (univ \ S0) := hv
    _ ≤ ℓ := hS0.2

theorem afa_feas_hit_pow (κ : ℕ) :
    (2 : ℕ) ^ (8 * (2 * Nat.log 2 (afdQ κ))) = afdQ κ ^ 16 := by
  have h : Nat.log 2 (afdQ κ) = afdLogQ κ := by
    unfold afdQ
    exact Nat.log_pow (by norm_num) _
  rw [h]
  unfold afdQ
  rw [← pow_mul]
  congr 1
  ring

open Classical in
theorem afa_feas_hit_card {σ : Type} (F : Finset (Finset σ)) (X : Finset σ) (c : ℕ)
    (hc : ∀ x : σ, (F.filter (fun A => x ∈ A)).card ≤ c)
    (hX : ∀ A ∈ F, ∃ y ∈ A, y ∈ X) : F.card ≤ X.card * c := by
  have hsub : F ⊆ X.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
    intro A hA
    obtain ⟨y, hy, hyX⟩ := hX A hA
    exact Finset.mem_biUnion.mpr ⟨y, hyX, Finset.mem_filter.mpr ⟨hA, hy⟩⟩
  calc F.card ≤ (X.biUnion (fun x => F.filter (fun A => x ∈ A))).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ X, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ X, c := Finset.sum_le_sum (fun x _ => hc x)
    _ = X.card * c := by rw [Finset.sum_const, smul_eq_mul]

-- proof of `afa_feas_hit` by claude-haiku (fallback, compile round 1)
/-- Some kept family is hit by `X_Ŝ`.
Proof: `X_Ŝ` hits `F(Ĥ, B)` (`MGraph.Proved.family_hits 0`) and
`|X_Ŝ| ≤ |Ŝ| + |B \ Ŝ| + ex(Ĥ - Ŝ) ≤ h` (`MGraph.Proved.family_card_forest`,
`card_sdiff_le`); `S2` of `afa_fams_spec` gives `F' ∈ fams` hit by `X_Ŝ`
(`HitsAll` is `MGraph.Hits`); `S1` and `afa_hits_card_le` give
`|F'| ≤ h · 6^8 2^{8 j} = Δ h` (`afa_two_pow_j`: `2^{8 j} = q^{16}`), so
`F'` is kept (`List.mem_filter`). -/
theorem afa_feas_hit (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) (Shat : Finset (Fin G.n))
    (hS : Shat ⊆ (afaShort G D B).verts) (hcard : Shat.card ≤ k - D.card)
    (hex : (afaShort G D B).toM.excess ((afaShort G D B).verts \ Shat) ≤ ℓ) :
    ∃ F' ∈ afaKept M G k ℓ D B,
      MGraph.Hits ((afaShort G D B).toM.XS (afaShort G D B).verts B Shat) F' := by
  have hBU := afa_short_B_sub G D B hok.2.1
  have hB0 := afa_short_forest G k ℓ D B hok
  have hfs := afa_fams_spec M hM G k ℓ D B
  have hfc := MGraph.Proved.family_card_forest (afaShort G D B).toM (afaShort G D B).verts B hBU hB0 Shat
  have hb : (B \ Shat).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
  have hXh : ((afaShort G D B).toM.XS (afaShort G D B).verts B Shat).card ≤ afaHh k ℓ D B := by
    unfold afaHh
    omega
  have hfam := MGraph.Proved.family_hits (afaShort G D B).toM 0 (afaShort G D B).verts B hBU hB0 Shat
  obtain ⟨F', hF'mem, hhit⟩ := hfs.2.2.1 _ hXh hfam
  have hS1 := hfs.2.1 F' hF'mem
  have hpow : (2 : ℕ) ^ (8 * (2 * Nat.log 2 (afdQ (k + ℓ)))) = afdQ (k + ℓ) ^ 16 :=
    afa_feas_hit_pow (k + ℓ)
  have hb2 := afa_feas_hit_card F' _ _ hS1.2 hhit
  rw [hpow] at hb2
  have hbound : F'.card ≤ 6 ^ 8 * afdQ (k + ℓ) ^ 16 * afaHh k ℓ D B := by
    calc F'.card ≤ ((afaShort G D B).toM.XS (afaShort G D B).verts B Shat).card *
          (6 ^ 8 * afdQ (k + ℓ) ^ 16) := hb2
      _ ≤ afaHh k ℓ D B * (6 ^ 8 * afdQ (k + ℓ) ^ 16) := by gcongr
      _ = 6 ^ 8 * afdQ (k + ℓ) ^ 16 * afaHh k ℓ D B := by ring
  exact ⟨F', List.mem_filter.mpr ⟨hF'mem, decide_eq_true hbound⟩, hhit⟩

-- proof of `afa_feas_local` by claude-haiku (fallback, compile round 1)
/-- The hit kept branch is feasible: with `S'' = toLocal (Ŝ ∩ V(G'))` and
`X = V(J) \ S''`, `j = ex(J[X])` and a marker set from `MGraph.markers_exists`,
`(X, M) ∈ F_j` and `j ≤ min(ℓ, |E(J)|)`.
Proof: `MGraph.Proved.family_restrict 0` with `S = Ŝ`: `ex(G' - S') ≤ ex(Ĥ - Ŝ) ≤ ℓ`
and `S'` meets every set of `Q'`. Transfer to `J` by `afa_toGraph_excess`
(`afa_fromLocal_toLocal`, `univ \ (univ \ S'') = S''`) and `afa_toLocal_meets`;
`|S''| = |S'| ≤ |Ŝ| ≤ k'` (`afa_toLocal_card`, `card_le_card inter_subset_left`).
Take `j = (ex(J[X])).toNat` (`MGraph.excess_nonneg`); `j ≤ |E(J[X])| ≤ |E(J)|`
(`afa_excess_le_edges`, `Finset.card_le_univ`); `MGraph.markers_exists` (←)
gives `M`. -/
theorem afa_feas_local (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) (Shat : Finset (Fin G.n))
    (hS : Shat ⊆ (afaShort G D B).verts) (hcard : Shat.card ≤ k - D.card)
    (hex : (afaShort G D B).toM.excess ((afaShort G D B).verts \ Shat) ≤ ℓ)
    (F' : afaFT G D B) (hF : F' ∈ afaKept M G k ℓ D B)
    (hhit : MGraph.Hits ((afaShort G D B).toM.XS (afaShort G D B).verts B Shat) F') :
    ∃ j ≤ min ℓ (afaJ G D B F').m, ∃ X Mk : Finset (Fin (afaJ G D B F').n),
      (afaJ G D B F').InFj (afaQs G D B F') (k - D.card) j X Mk := by
  have hBU := afa_short_B_sub G D B hok.2.1
  have hB0 := afa_short_forest G k ℓ D B hok
  have hfr := MGraph.Proved.family_restrict (afaShort G D B).toM 0 (afaShort G D B).verts B hBU hB0 F'
    (fun A hA => (afa_fams_spec M hM G k ℓ D B).2.2.2.2 F' (afa_kept_mem M G k ℓ D B F' hF).1 A hA)
    Shat
  have hexA : (afaGp G D B F').excess (afaX G D B F' \ (Shat ∩ afaX G D B F')) ≤ ℓ :=
    le_trans hfr.2.2.2.1 hex
  have hmeet := hfr.2.2.2.2 hhit
  obtain ⟨S2, hS2⟩ : ∃ S2 : Finset (Fin (afaX G D B F').card),
      S2 = toLocal (afaX G D B F') (Shat ∩ afaX G D B F') := ⟨_, rfl⟩
  have hfl : fromLocal (afaX G D B F') S2 = Shat ∩ afaX G D B F' := by
    rw [hS2]
    exact afa_fromLocal_toLocal _ _ Finset.inter_subset_right
  have hcS2 : S2.card ≤ Shat.card := by
    rw [hS2, afa_toLocal_card _ _ Finset.inter_subset_right]
    exact Finset.card_le_card Finset.inter_subset_left
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin (afaJ G D B F').n), X = univ \ S2 := ⟨_, rfl⟩
  have hJX : (afaJ G D B F').toM.excess X =
      (afaGp G D B F').excess (afaX G D B F' \ fromLocal (afaX G D B F') S2) :=
    (congrArg (fun Y : Finset (Fin (afaX G D B F').card) =>
      ((afaGp G D B F').toGraph (afaX G D B F')).toM.excess Y) hX).trans
      (afa_toGraph_excess (afaGp G D B F') (afaX G D B F') S2)
  rw [hfl] at hJX
  have hexJ : (afaJ G D B F').toM.excess X ≤ (ℓ : ℤ) := hJX.trans_le hexA
  have hXS : univ \ X = S2 := by
    rw [hX]
    exact afa_lift_excess_sdsd S2
  have hcardX : (univ \ X).card ≤ k - D.card := by
    rw [hXS]
    exact le_trans hcS2 hcard
  have hQX : ∀ q ∈ afaQs G D B F', ∃ v ∈ q, v ∉ X := by
    intro q hq
    unfold afaQs at hq
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hq
    obtain ⟨v, hvQ, hvS⟩ := hmeet Q (Finset.mem_toList.mp hQ)
    obtain ⟨i, hiQ, hiS2⟩ := (afa_toLocal_meets (afaX G D B F') Q S2).mpr
      ⟨v, hvQ, by rw [hfl]; exact hvS⟩
    refine ⟨i, hiQ, fun hiX => ?_⟩
    rw [hX] at hiX
    exact (Finset.mem_sdiff.mp hiX).2 hiS2
  have hex_le_j := Int.self_le_toNat ((afaJ G D B F').toM.excess X)
  have hj_le_edges : ((afaJ G D B F').toM.excess X).toNat ≤ ((afaJ G D B F').toM.edgesIn X).card := by
    have h := afa_excess_le_edges (afaJ G D B F').toM X
    omega
  have hj_le_m : ((afaJ G D B F').toM.excess X).toNat ≤ (afaJ G D B F').m := by
    have h := Finset.card_le_univ ((afaJ G D B F').toM.edgesIn X)
    rw [Fintype.card_fin] at h
    omega
  have hjℓ : ((afaJ G D B F').toM.excess X).toNat ≤ ℓ := by
    omega
  obtain ⟨M, hMX, hmeetM, hcountM⟩ := (MGraph.markers_exists (afaJ G D B F').toM X
    (((afaJ G D B F').toM.excess X).toNat)).mpr ⟨hex_le_j, hj_le_edges⟩
  exact ⟨_, le_min hjℓ hj_le_m, X, M, ⟨⟨hMX, hcardX, hQX⟩, hmeetM, hcountM⟩⟩

/-- If a solution contains `D`, some kept branch is feasible.
Proof: `afa_feas_shat`, `afa_feas_hit`, `afa_feas_local`. -/
theorem afa_feasible (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B S0 : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) (hS0 : G.IsAFDSol k ℓ S0)
    (hDS : D ⊆ S0) :
    ∃ F' ∈ afaKept M G k ℓ D B, ∃ j ≤ min ℓ (afaJ G D B F').m,
      ∃ X Mk : Finset (Fin (afaJ G D B F').n),
        (afaJ G D B F').InFj (afaQs G D B F') (k - D.card) j X Mk := by
  obtain ⟨Shat, hS, hcard, hex⟩ := afa_feas_shat G k ℓ D B S0 hok hS0 hDS
  obtain ⟨F', hF, hhit⟩ := afa_feas_hit M hM G k ℓ D B hok Shat hS hcard hex
  exact ⟨F', hF, afa_feas_local M hM G k ℓ D B hok Shat hS hcard hex F' hF hhit⟩

/-- The phase returns only verified solutions.
Proof: `afa_phase_eval`, `afa_firstSome_eval_some`, `afa_branch_sound`. -/
theorem afa_phase_sound (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (pre : List ℕ) (S : Finset (Fin G.n))
    (h : (afaPhase G k ℓ D B pre).eval (withTape M ρ) = some S) : G.IsAFDSol k ℓ S := by
  rw [afa_phase_eval] at h
  obtain ⟨b, -, hb⟩ := afa_firstSome_eval_some _ _ _ _ h
  rw [afa_branch_eq] at hb
  exact afa_branch_sound M ρ G k ℓ D _ _ _ _ _ S hb

theorem afa_phase_local_fs {β α : Type} (M N : Model (WithCoins DelOps) ℕ) (l : List β)
    (f : β → Prog (WithCoins DelOps) (Option α))
    (h : ∀ b ∈ l, (f b).eval M = (f b).eval N) :
    (firstSome l f).eval M = (firstSome l f).eval N := by
  induction l with
  | nil => simp [firstSome]
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    simp only [firstSome, Prog.eval_bind]
    rw [hb]
    cases (f b).eval N with
    | none => exact ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    | some a => rfl

-- proof of `afa_phase_local` by claude-haiku (fallback, compile round 3)
/-- The phase reads only the cells `addr (pre ++ 1 :: _)`.
Proof: `afa_phase_eval` (the kept list does not depend on the tape); a
`firstSome` whose calls agree (`afa_branch_local` at prefix `pre ++ [1, b]`,
`List.append_assoc`, `List.singleton_append`) agrees: induction on the list,
`simp [firstSome, Prog.eval_bind]`. -/
theorem afa_phase_local (M : Model DelOps ℕ) {T : ℕ} (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (pre : List ℕ) (ρ ρ' : Tape T)
    (h : ∀ l n, readTape ρ (addr (pre ++ 1 :: l)) n = readTape ρ' (addr (pre ++ 1 :: l)) n) :
    (afaPhase G k ℓ D B pre).eval (withTape M ρ) = (afaPhase G k ℓ D B pre).eval (withTape M ρ') := by
  rw [afa_phase_eval M ρ G k ℓ D B pre, afa_phase_eval M ρ' G k ℓ D B pre]
  apply afa_phase_local_fs
  intro bF _
  have hcell : ∀ l n, readTape ρ (addr (pre ++ [1, bF.1] ++ l)) n =
      readTape ρ' (addr (pre ++ [1, bF.1] ++ l)) n := fun l n => by
    simpa using h (bF.1 :: l) n
  exact afa_branch_local M G k ℓ D _ (afaJ G D B bF.2) (afaQs G D B bF.2)
    (fromLocal (afaX G D B bF.2)) (pre ++ [1, bF.1]) ρ ρ' hcell

-- proof of `afa_phase_prob` by claude-haiku (fallback, compile round 1)
/-- The phase of a good tuple succeeds with probability at least `1/2`.
Proof: `afa_feasible` gives a kept `F'` at index `b` (`List.mem_iff_getElem`;
`(b, F') ∈ (range |kept|).zip kept`, `List.mem_zip`-style via `List.getElem_zip`);
`afa_branch_prob` for it (`afa_kept_repOK`; `afaBranch` unfolds to
`afdBranchOf`) gives `T₀`. For
`T ≥ T₀`: `rnd_tapeProb_mono` with `afa_phase_eval` and
`afa_firstSome_ne_none`. -/
theorem afa_phase_prob (M : Model DelOps ℕ) (hM : AFDAdmissible M) (hiso : IsolationLemma)
    (G : Graph) (k ℓ : ℕ) (D B S0 : Finset (Fin G.n)) (pre : List ℕ) (hκ : 1 ≤ k + ℓ)
    (hok : afaTupleOK G k ℓ D B) (hS0 : G.IsAFDSol k ℓ S0) (hDS : D ⊆ S0) :
    ∃ T₀, ∀ T ≥ T₀, (1 / 2 : ℝ) ≤
      tapeProb T (fun ρ => (afaPhase G k ℓ D B pre).eval (withTape M ρ) ≠ none) := by
  obtain ⟨F', hF', j, hj, X, Mk, hIn⟩ := afa_feasible M hM G k ℓ D B S0 hok hS0 hDS
  obtain ⟨i, hi, hiF⟩ := List.mem_iff_getElem.mp hF'
  obtain ⟨T₀, hT₀⟩ := afa_branch_prob M hM.toCoreAdmissible hiso G k ℓ D
    (afdNStar (k + ℓ) (afdQ (k + ℓ))) (afaJ G D B F') (afaQs G D B F') (fromLocal (afaX G D B F')) (pre ++ [1, i])
    (afa_kept_repOK M hM G k ℓ D B hok F' hF') ⟨j, hj, X, Mk, hIn⟩
  refine ⟨T₀, fun T hT => le_trans (hT₀ T hT) (rnd_tapeProb_mono T _ _ fun ρ hb => ?_)⟩
  rw [afa_phase_eval M ρ G k ℓ D B pre]
  refine afa_firstSome_ne_none (withTape M ρ) _ _ (i, F') ?_ ?_
  · exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp [hiF]⟩
  · exact hb

/-! ## Trials -/

/-- A trial evaluates as the structural trial followed by the phase.
Proof: `rw [afa_trial_eq]`; `simp only [Prog.eval_bind]`; `cases` on the
structural trial's result; `rfl`. -/
theorem afa_trial_eval (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (A0 : Finset (Fin G.n)) (pre : List ℕ) :
    (afdOneTrial G k ℓ A0 pre).eval (withTape M ρ) =
      match (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
          (fun D => G.toM.excess (univ \ D) ≤ ℓ) (pre ++ [0])).eval (withTape M ρ) with
      | .fail => none
      | .sol D => some D
      | .tuple D B => (afaPhase G k ℓ D B pre).eval (withTape M ρ) := by
  rw [afa_trial_eq]
  simp only [Prog.eval_bind]
  rcases (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) (pre ++ [0])).eval (withTape M ρ) with D | ⟨D, B⟩ | _ <;> rfl

/-- A trial returns only solutions.
Proof: `afa_trial_eval`; case on the structural trial's result: `sol` by
`Proved.afd_trial` (first part, `hA0`, `hcard`), `tuple` by
`afa_phase_sound`. -/
theorem afa_trial_sound (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (A0 : Finset (Fin G.n)) (pre : List ℕ) (hA0 : G.toM.InPi 0 (univ \ A0))
    (hcard : A0.card ≤ 2 * (k + ℓ)) (S : Finset (Fin G.n))
    (h : (afdOneTrial G k ℓ A0 pre).eval (withTape M ρ) = some S) : G.IsAFDSol k ℓ S := by
  rw [afa_trial_eval] at h
  have hs := (Proved.afd_trial M G k ℓ A0 (pre ++ [0]) hA0 hcard).1 T ρ
  revert h hs
  rcases (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) (pre ++ [0])).eval (withTape M ρ) with D | ⟨D, B⟩ | _
  · intro h hs
    simp only [Option.some.injEq] at h
    subst h
    exact hs.2
  · intro h _
    exact afa_phase_sound M ρ G k ℓ D B pre S h
  · intro h _
    simp at h

/-- The structural trial of a trial at prefix `pre` reads only the cells
`addr (pre ++ 0 :: _)`.
Proof: `unfold structTrial`; `rtr_loop_local` with `pre ++ [0]`, the addresses
`addr ((pre ++ [0]) ++ [j, b]) = addr (pre ++ 0 :: [j, b])`
(`List.append_assoc`, `List.singleton_append`). -/
theorem afa_struct_local (M : Model DelOps ℕ) {T : ℕ} (G : Graph) (k ℓ : ℕ)
    (A0 : Finset (Fin G.n)) (pre : List ℕ) (ρ ρ' : Tape T)
    (h : ∀ l n, readTape ρ (addr (pre ++ 0 :: l)) n = readTape ρ' (addr (pre ++ 0 :: l)) n) :
    (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ (fun D => G.toM.excess (univ \ D) ≤ ℓ)
        (pre ++ [0])).eval (withTape M ρ) =
      (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ (fun D => G.toM.excess (univ \ D) ≤ ℓ)
        (pre ++ [0])).eval (withTape M ρ') := by
  unfold structTrial
  apply rtr_loop_local
  intro j _ b n
  have e : pre ++ [0] ++ [j, b] = pre ++ 0 :: [j, b] := by simp
  rw [e]
  exact h _ n

/-- A trial reads only the cells `addr (pre ++ _)`.
Proof: `afa_trial_eval`; `afa_struct_local` and `afa_phase_local`
(both prefixes extend `pre`). -/
theorem afa_trial_local (M : Model DelOps ℕ) {T : ℕ} (G : Graph) (k ℓ : ℕ)
    (A0 : Finset (Fin G.n)) (pre : List ℕ) (ρ ρ' : Tape T)
    (h : ∀ l n, readTape ρ (addr (pre ++ l)) n = readTape ρ' (addr (pre ++ l)) n) :
    (afdOneTrial G k ℓ A0 pre).eval (withTape M ρ) =
      (afdOneTrial G k ℓ A0 pre).eval (withTape M ρ') := by
  rw [afa_trial_eval, afa_trial_eval,
    afa_struct_local M G k ℓ A0 pre ρ ρ' (fun l n => h (0 :: l) n)]
  rcases (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) (pre ++ [0])).eval (withTape M ρ') with D | ⟨D, B⟩ | _
  · rfl
  · exact afa_phase_local M G k ℓ D B pre ρ ρ' (fun l n => h (1 :: l) n)
  · rfl

-- proof of `afa_trial_prob` by claude-haiku (fallback, compile round 4)
/-- A trial succeeds with probability at least `e^{-6k/q}/2` on long
enough tapes.
Proof: `Proved.afd_trial` (second part, at prefix `pre ++ [0]`) gives `T₁`;
`rnd_uniform_T0` over the finitely many `(D, B)` of `afa_phase_prob` gives
`T₂`; `T₀ = max T₁ T₂`. Apply `afa_cond_prob` with prefix `pre`, `i = 0`,
`φ ρ =` the structural trial's result (`afa_struct_local`; classical
`DecidableEq (TrialRes G.n)`), `Good b = rtrGood S0 b ∧ (∀ D B, b = .tuple D B →
afaTupleOK G k ℓ D B)` (every outcome of the structural trial meets the second
conjunct by `Proved.afd_trial`'s first part, so `P(Good φ) = P(rtrGood S0 φ)`
by `rnd_tapeProb_mono` both ways, `≥ e^{-6k/q}`), and `Ev` the event
"`sol`, or `tuple D B` whose phase succeeds" (`afa_phase_local`: the phase
reads only `addr (pre ++ 1 :: _)`, not of the form `addr (pre ++ 0 :: _)`,
`afa_addr_prefix_ne`; for a good tuple `afa_phase_prob` applies; for `sol`
the probability is `1`, `rnd_tapeProb_of_true`). Then `rnd_tapeProb_mono`
with `afa_trial_eval`. -/
theorem afa_trial_prob (M : Model DelOps ℕ) (hM : AFDAdmissible M) (hiso : IsolationLemma)
    (G : Graph) (k ℓ : ℕ) (A0 S0 : Finset (Fin G.n)) (pre : List ℕ) (hκ : 1 ≤ k + ℓ)
    (hA0 : G.toM.InPi 0 (univ \ A0)) (hcard : A0.card ≤ 2 * (k + ℓ))
    (hS0 : G.IsAFDSol k ℓ S0) :
    ∃ T₀, ∀ T ≥ T₀, (1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤
      tapeProb T (fun ρ => (afdOneTrial G k ℓ A0 pre).eval (withTape M ρ) ≠ none) := by
  classical
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨T₂, hT₂⟩ := rnd_uniform_T0 (α := Finset (Fin G.n) × Finset (Fin G.n))
    (fun p T => afaTupleOK G k ℓ p.1 p.2 → p.1 ⊆ S0 →
      (1 / 2 : ℝ) ≤ tapeProb T (fun ρ => (afaPhase G k ℓ p.1 p.2 pre).eval (withTape M ρ) ≠ none))
    (fun p => by
      by_cases hyp : afaTupleOK G k ℓ p.1 p.2 ∧ p.1 ⊆ S0
      · obtain ⟨T₀, hT₀⟩ := afa_phase_prob M hM hiso G k ℓ p.1 p.2 S0 pre hκ hyp.1 hS0 hyp.2
        exact ⟨T₀, fun T hT _ _ => hT₀ T hT⟩
      · exact ⟨0, fun T _ h1 h2 => absurd ⟨h1, h2⟩ hyp⟩)
  obtain ⟨T₁, hT₁⟩ := (Proved.afd_trial M G k ℓ A0 (pre ++ [0]) hA0 hcard).2 S0 hS0
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : T₂ ≤ T := le_trans (le_max_right _ _) hT
  have key : ∀ (D B : Finset (Fin G.n)) (ρ ρ' : Tape T),
      (∀ p n, (∀ l, p ≠ addr (pre ++ 0 :: l)) → readTape ρ p n = readTape ρ' p n) →
      (afaPhase G k ℓ D B pre).eval (withTape M ρ) = (afaPhase G k ℓ D B pre).eval (withTape M ρ') := by
    intro D B ρ ρ' hp
    exact afa_phase_local M G k ℓ D B pre ρ ρ' (fun l n => hp _ n (fun l' =>
      afa_addr_prefix_ne pre (by norm_num) l l'))
  have hcond := afa_cond_prob (T := T) (β := TrialRes G.n) pre 0
    (fun ρ => (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ (fun D => G.toM.excess (univ \ D) ≤ ℓ)
      (pre ++ [0])).eval (withTape M ρ))
    (fun b => rtrGood S0 b ∧ ∀ D B, b = TrialRes.tuple D B → afaTupleOK G k ℓ D B)
    (fun b ρ => match b with
      | TrialRes.tuple D B => (afaPhase G k ℓ D B pre).eval (withTape M ρ) ≠ none
      | _ => True)
    (1 / 2 : ℝ) hc0
    (fun ρ ρ' h => afa_struct_local M G k ℓ A0 pre ρ ρ' h)
    (fun b ρ ρ' hp => by
      cases b with
      | sol D => exact Iff.rfl
      | tuple D B =>
        show (afaPhase G k ℓ D B pre).eval (withTape M ρ) ≠ none ↔
          (afaPhase G k ℓ D B pre).eval (withTape M ρ') ≠ none
        rw [key D B ρ ρ' hp]
      | fail => exact Iff.rfl)
    (fun b hb => by
      cases b with
      | sol D =>
        refine (by norm_num : (1 / 2 : ℝ) ≤ 1).trans
          (le_of_eq (rnd_tapeProb_of_true T _ (fun _ => trivial)).symm)
      | tuple D B =>
        exact hT₂ T hT2 (D, B) (hb.2 D B rfl) hb.1
      | fail => exact (show False from hb.1).elim)
  have hP : Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤ tapeProb T (fun ρ =>
      (fun b => rtrGood S0 b ∧ ∀ D B, b = TrialRes.tuple D B → afaTupleOK G k ℓ D B)
        ((structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ (fun D => G.toM.excess (univ \ D) ≤ ℓ)
          (pre ++ [0])).eval (withTape M ρ))) := by
    refine le_trans (hT₁ T hT1) (rnd_tapeProb_mono T _ _ (fun ρ hρ => ?_))
    have hA := (Proved.afd_trial M G k ℓ A0 (pre ++ [0]) hA0 hcard).1 T ρ
    try dsimp only
    generalize (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ (fun D => G.toM.excess (univ \ D) ≤ ℓ)
      (pre ++ [0])).eval (withTape M ρ) = r at hρ hA ⊢
    cases r with
    | sol D => exact ⟨trivial, fun D' B' h => by cases h⟩
    | tuple D B =>
      refine ⟨hρ, fun D' B' h => ?_⟩
      cases h
      exact ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2⟩
    | fail => exact (show False from hρ).elim
  refine le_trans (mul_le_mul_of_nonneg_left hP hc0) (le_trans hcond (rnd_tapeProb_mono T _ _ (fun ρ hρ => ?_)))
  try dsimp only at hρ ⊢
  obtain ⟨hG, hE⟩ := hρ
  rw [afa_trial_eval M ρ G k ℓ A0 pre]
  generalize (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ (fun D => G.toM.excess (univ \ D) ≤ ℓ)
    (pre ++ [0])).eval (withTape M ρ) = r at hG hE ⊢
  cases r with
  | sol D => simp
  | tuple D B => exact hE
  | fail => exact (show False from hG.1).elim

/-! ## The algorithm -/

open Classical in
/-- The forest modulator `A₀` computed by `afd` (it does not depend on the tape). -/
noncomputable def afaA0 (M : Model DelOps ℕ) (G : Graph) : Finset (Fin G.n) :=
  FVSAlg.project G (M.evalQuery (DelOps.approx (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G)) ∪
    FVSAlg.loopVerts G)

/-- `A₀` is a feedback vertex set.
Proof: `project_isFVS` with `hM.approx_correct` (`subdivide_simpleOn`);
`Graph.IsFVS` unfolds to `IsFVSOn univ`. -/
theorem afa_A0_forest (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) :
    G.toM.InPi 0 (univ \ afaA0 M G) := by
  have h := hM.approx_correct (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G)
    (subdivide_simpleOn G)
  have := project_isFVS G h.1
  exact this.2

-- proof of `afa_A0_card` by claude-haiku (fallback, compile round 4)
/-- On a YES instance `|A₀| ≤ 2κ`.
Proof: `afa_fvs_of_afdSol` gives an FVS of size `≤ κ`; `exists_subdivide_fvs`
gives `T` with `|T| ≤ κ - |L|` on the simple part (`L = loopVerts G`);
`hM.approx_correct` gives `|A| ≤ 2|T|`; `card_project_le`,
`card_union_le`: `|A₀| ≤ 2(κ - |L|) + |L| ≤ 2κ` (`omega`). Beware: `afaA0`
is elaborated under `open Classical`; if `omega` sees two copies of the same
cardinality (different `DecidableEq` instances in `∪`/`\`), unify them with
`convert`/`Finset.card_congr`/`congr 1` or `simp only [afaA0]` first. -/
theorem afa_A0_card (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (S : Finset (Fin G.n)) (hS : G.IsAFDSol k ℓ S) : (afaA0 M G).card ≤ 2 * (k + ℓ) := by
  obtain ⟨F, hFc, hF⟩ := afa_fvs_of_afdSol G k ℓ S hS
  obtain ⟨T, hT, hTf⟩ := exists_subdivide_fvs G hF hFc
  have hL := card_loopVerts_le_of_isFVS G hF
  have happ := (hM.approx_correct (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G)
    (subdivide_simpleOn G)).2 T hTf
  unfold afaA0
  refine le_trans (card_project_le G _) (le_trans (Finset.card_union_le _ _) ?_)
  calc _ ≤ 2 * T.card + (FVSAlg.loopVerts G).card := Nat.add_le_add_right happ _
    _ ≤ 2 * (k + ℓ - (FVSAlg.loopVerts G).card) + (FVSAlg.loopVerts G).card :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 hT) _
    _ ≤ 2 * (k + ℓ) := by omega

/-- `afd`, evaluated.
Proof: `unfold afd afaA0`; `simp only [Prog.eval_bind, Prog.eval_lift, withTape]`;
`split_ifs <;> rfl`. -/
theorem afa_afd_eval (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ) :
    (afd G k ℓ).eval (withTape M ρ) =
      if G.toM.excess univ ≤ ℓ then some ∅
      else if G.n ≤ k then some univ
      else if k = 0 then none
      else if 2 * (k + ℓ) < (afaA0 M G).card then none
      else if (afaA0 M G).card ≤ k then some (afaA0 M G)
      else (firstSome (List.range (afdTrials k ℓ))
        (fun t => afdOneTrial G k ℓ (afaA0 M G) [t])).eval (withTape M ρ) := by
  unfold afd afaA0
  by_cases h1 : G.toM.excess univ ≤ ℓ
  · simp [h1]
  by_cases h2 : G.n ≤ k
  · simp [h1, h2]
  by_cases h3 : k = 0
  · subst h3
    have h0 : G.n ≠ 0 := by omega
    simp [h1, h0]
  simp only [h1, h2, h3, ite_false, Prog.eval_bind, Prog.eval_lift, afa_withTape_det]
  split_ifs <;> first | rfl | contradiction

/-- `afd`, cost.
Proof: `unfold afd afaA0`; `simp only [Prog.time_bind, Prog.time_lift, Prog.eval_lift, withTape]`;
`split_ifs <;> simp`. -/
theorem afa_afd_time_eq (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ) :
    (afd G k ℓ).time (withTape M ρ) =
      M.cost (DelOps.step G) +
      (if G.toM.excess univ ≤ ℓ then 0
      else if G.n ≤ k then 0
      else if k = 0 then 0
      else M.cost (DelOps.approx (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G)) +
        M.cost (DelOps.step G) +
        (if 2 * (k + ℓ) < (afaA0 M G).card then 0
        else if (afaA0 M G).card ≤ k then 0
        else (firstSome (List.range (afdTrials k ℓ))
          (fun t => afdOneTrial G k ℓ (afaA0 M G) [t])).time (withTape M ρ))) := by
  unfold afd afaA0
  by_cases h1 : G.toM.excess univ ≤ ℓ
  · simp [h1, afa_withTape_cost_det]
  by_cases h2 : G.n ≤ k
  · simp [h1, h2, afa_withTape_cost_det]
  by_cases h3 : k = 0
  · subst h3
    have h0 : G.n ≠ 0 := by omega
    simp [h1, h0, afa_withTape_cost_det]
  simp only [h1, h2, h3, ite_false, Prog.time_bind, Prog.time_lift,
    Prog.eval_lift, afa_withTape_det, afa_withTape_cost_det]
  split_ifs <;> first | contradiction | (simp; done) | (simp only [add_assoc]; rfl)

/-- Soundness of `afd` for every tape.
Proof: `afa_afd_eval`; `split_ifs`. `∅`: `card_empty`, `univ \ ∅ = univ`.
`univ`: `card_univ`, `Fintype.card_fin`, `ex(G[∅]) = 0`
(`afa_excess_le_zero_of_forest` with `inPi_zero_empty`, `univ \ univ = ∅`).
`A₀`: `|A₀| ≤ k` and `ex(G - A₀) ≤ 0` (`afa_A0_forest`,
`afa_excess_le_zero_of_forest`). Trials: `afa_firstSome_eval_some` and
`afa_trial_sound` (`afa_A0_forest`, `2κ ≥ |A₀|`). -/
theorem afa_afd_sound (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (T : ℕ) (ρ : Tape T) :
    match (afd G k ℓ).eval (withTape M ρ) with
    | none => True
    | some S => G.IsAFDSol k ℓ S := by
  have hA0 := afa_A0_forest M hM G
  rw [afa_afd_eval]
  split_ifs with h1 h2 h3 h4 h5
  · refine ⟨by simp, ?_⟩
    simpa using h1
  · refine ⟨by simpa using h2, ?_⟩
    have : G.toM.excess (univ \ univ) ≤ 0 :=
      afa_excess_le_zero_of_forest G.toM (by simpa using MGraph.inPi_zero_empty G.toM)
    have hℓ : (0 : ℤ) ≤ ℓ := by positivity
    exact le_trans this hℓ
  · trivial
  · trivial
  · refine ⟨h5, ?_⟩
    have := afa_excess_le_zero_of_forest G.toM hA0
    have hℓ : (0 : ℤ) ≤ ℓ := by positivity
    exact le_trans this hℓ
  · rcases hr : (firstSome (List.range (afdTrials k ℓ))
        (fun t => afdOneTrial G k ℓ (afaA0 M G) [t])).eval (withTape M ρ) with _ | S
    · trivial
    · obtain ⟨t, -, ht⟩ := afa_firstSome_eval_some _ _ _ _ hr
      exact afa_trial_sound M ρ G k ℓ (afaA0 M G) [t] hA0 (by omega) S ht

theorem afa_afd_prob_pow (p : ℝ) (n : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpn : 4 / 3 ≤ p * (n : ℝ)) : (1 - p) ^ n ≤ 1 / 3 := by
  have h1 : (1 - p) ^ n ≤ Real.exp (-p) ^ n :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) n
  have h2 : Real.exp (-p) ^ n = Real.exp (-(p * (n : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : Real.exp (-(p * (n : ℝ))) ≤ Real.exp (-(4 / 3 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-(4 / 3 : ℝ)) ≤ 1 / 3 := by
    have h43 := Real.quadratic_le_exp_of_nonneg (x := 4 / 3) (by norm_num)
    calc Real.exp (-(4 / 3 : ℝ)) = 1 / Real.exp (4 / 3) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

-- proof of `afa_afd_prob` by claude-haiku (fallback, compile round 5)
/-- Success probability `2/3` on YES instances.
Proof: `afa_afd_eval`; `split_ifs`. The deterministic `some` cases have
probability `1` (`rnd_tapeProb_of_true`). `k = 0` contradicts the YES
instance (`S = ∅`, `ex(G) ≤ ℓ`). `2κ < |A₀|` contradicts `afa_A0_card`.
Otherwise `k ≥ 1`: `rnd_uniform_T0` over `Fin (afdTrials k ℓ)` of
`afa_trial_prob` (prefix `[t]`, `afa_A0_forest`, `afa_A0_card`) gives `T₀`;
`afa_firstSome_range_prob` with `pre = []` (`afa_trial_local`;
`[] ++ t :: l = t :: l`) and `p = e^{-6k/q}/2` (`p ≤ 1`:
`Real.exp_le_one_iff`, `Real.exp_pos`), and `afa_trials_amplify`. -/
theorem afa_afd_prob (M : Model DelOps ℕ) (hM : AFDAdmissible M) (hiso : IsolationLemma)
    (G : Graph) (k ℓ : ℕ) (hyes : ∃ S, G.IsAFDSol k ℓ S) :
    ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
      tapeProb T (fun ρ => (afd G k ℓ).eval (withTape M ρ) ≠ none) := by
  obtain ⟨S, hS⟩ := hyes
  have hA0card := afa_A0_card M hM G k ℓ S hS
  by_cases h1 : G.toM.excess univ ≤ ℓ
  · refine ⟨0, fun T _ => ?_⟩
    have h := rnd_tapeProb_of_true T (fun ρ => (afd G k ℓ).eval (withTape M ρ) ≠ none)
      (fun ρ => by (try dsimp only); rw [afa_afd_eval, if_pos h1]; simp)
    rw [h]
    norm_num
  by_cases h2 : G.n ≤ k
  · refine ⟨0, fun T _ => ?_⟩
    have h := rnd_tapeProb_of_true T (fun ρ => (afd G k ℓ).eval (withTape M ρ) ≠ none)
      (fun ρ => by (try dsimp only); rw [afa_afd_eval, if_neg h1, if_pos h2]; simp)
    rw [h]
    norm_num
  by_cases h3 : k = 0
  · exfalso
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by have := hS.1; omega)
    apply h1
    have h' := hS.2
    rw [hS0, Finset.sdiff_empty] at h'
    exact h'
  by_cases h4 : 2 * (k + ℓ) < (afaA0 M G).card
  · exfalso
    omega
  by_cases h5 : (afaA0 M G).card ≤ k
  · refine ⟨0, fun T _ => ?_⟩
    have h := rnd_tapeProb_of_true T (fun ρ => (afd G k ℓ).eval (withTape M ρ) ≠ none)
      (fun ρ => by (try dsimp only); rw [afa_afd_eval, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]; simp)
    rw [h]
    norm_num
  have hk1 : 1 ≤ k + ℓ := by omega
  have hE0 : 0 < Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) := Real.exp_pos _
  have hE1 : Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h6 : (0 : ℝ) ≤ 6 * (k : ℝ) / afdQ (k + ℓ) := by positivity
    rw [show (-6 * (k : ℝ) / afdQ (k + ℓ)) = -(6 * (k : ℝ) / afdQ (k + ℓ)) by ring]
    linarith
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) :=
    mul_nonneg hc0 hE0.le
  have hp1 : (1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤ 1 := by
    calc (1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤ 1 * 1 :=
          mul_le_mul (by norm_num) hE1 hE0.le zero_le_one
      _ = 1 := by norm_num
  have hEE : Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) * Real.exp (6 * (k : ℝ) / afdQ (k + ℓ)) = 1 := by
    rw [← Real.exp_add, show (-6 * (k : ℝ) / afdQ (k + ℓ)) + 6 * (k : ℝ) / afdQ (k + ℓ) = 0 by ring,
      Real.exp_zero]
  have hNge : 4 * Real.exp (6 * (k : ℝ) / afdQ (k + ℓ)) ≤ (afdTrials k ℓ : ℝ) := Nat.le_ceil _
  have hEN : 4 ≤ Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) * (afdTrials k ℓ : ℝ) := by
    have h1' := mul_le_mul_of_nonneg_left hNge hE0.le
    have h2' : Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) * (4 * Real.exp (6 * (k : ℝ) / afdQ (k + ℓ))) = 4 := by
      linear_combination 4 * hEE
    linarith
  have hp_ge : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  have hpn : 4 / 3 ≤ ((1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ))) * (afdTrials k ℓ : ℝ) := by
    have h3' := mul_le_mul_of_nonneg_right hp_ge (show (0 : ℝ) ≤ Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) * (afdTrials k ℓ : ℝ) by linarith)
    nlinarith
  obtain ⟨T₂, hT₂⟩ := rnd_uniform_T0 (α := Fin (afdTrials k ℓ))
    (fun i T => (1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤
      tapeProb T (fun ρ => (afdOneTrial G k ℓ (afaA0 M G) [i.val]).eval (withTape M ρ) ≠ none))
    (fun i => afa_trial_prob M hM hiso G k ℓ (afaA0 M G) S [i.val] hk1 (afa_A0_forest M hM G)
      hA0card hS)
  refine ⟨T₂, fun T hT => ?_⟩
  have hloc : ∀ (i : ℕ) (ρ ρ' : Tape T), (∀ l n, readTape ρ (addr ([] ++ i :: l)) n =
      readTape ρ' (addr ([] ++ i :: l)) n) →
      (afdOneTrial G k ℓ (afaA0 M G) [i]).eval (withTape M ρ) =
        (afdOneTrial G k ℓ (afaA0 M G) [i]).eval (withTape M ρ') := by
    intro i ρ ρ' h
    exact afa_trial_local M G k ℓ (afaA0 M G) [i] ρ ρ' (fun l n => by simpa using h l n)
  have hprob : ∀ i < afdTrials k ℓ,
      (1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)) ≤
        tapeProb T (fun ρ => (afdOneTrial G k ℓ (afaA0 M G) [i]).eval (withTape M ρ) ≠ none) :=
    fun i hi => hT₂ T hT ⟨i, hi⟩
  have hfs := afa_firstSome_range_prob M [] (fun t => afdOneTrial G k ℓ (afaA0 M G) [t])
    T (afdTrials k ℓ) _ hp1 hloc hprob
  have heq : ∀ ρ : Tape T, (afd G k ℓ).eval (withTape M ρ) =
      (firstSome (List.range (afdTrials k ℓ)) (fun t => afdOneTrial G k ℓ (afaA0 M G) [t])).eval
        (withTape M ρ) := fun ρ => by
    rw [afa_afd_eval, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  have hmono : tapeProb T (fun ρ => (firstSome (List.range (afdTrials k ℓ))
      (fun t => afdOneTrial G k ℓ (afaA0 M G) [t])).eval (withTape M ρ) ≠ none) ≤
      tapeProb T (fun ρ => (afd G k ℓ).eval (withTape M ρ) ≠ none) :=
    rnd_tapeProb_mono T _ _ (fun ρ hρ => by
      try dsimp only
      rw [heq ρ]
      exact hρ)
  have hpow := afa_afd_prob_pow ((1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ)))
    (afdTrials k ℓ) hp0 hp1 hpn
  have hbig : 2 / 3 ≤ 1 - (1 - (1 / 2 : ℝ) * Real.exp (-6 * (k : ℝ) / afdQ (k + ℓ))) ^
      afdTrials k ℓ := by linarith
  exact le_trans hbig (le_trans hfs hmono)


/-! ## Time

Every layer is bounded by `pdaBnd C G κ = 2^{C κ / s(κ)^{1/19}} (|I| + 2)^C`
(`κ = k + ℓ`), reusing the bound algebra of `thm:pd` (`q` of `thm:afd` is
`q` of `thm:pd` at `κ`). -/

/-- `q` of `thm:afd` at `κ` is `q` of `thm:pd` at `κ`. -/
theorem afa_Q_eq (κ : ℕ) : afdQ κ = pdQ κ := rfl

/-- `κ ≤ n*`, and `n*` of `thm:afd` is at most `n*` of `thm:pd`. -/
theorem afa_NStar_le (κ : ℕ) :
    κ ≤ afdNStar κ (afdQ κ) ∧ afdNStar κ (afdQ κ) ≤ pdNStar κ (pdQ κ) := by
  rw [afa_Q_eq]
  have hq : 32 ≤ pdQ κ := aft_afdQ_ge κ
  have h18 : κ ≤ κ * pdQ κ ^ 18 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 18)
  have e1 : afdNStar κ (pdQ κ) =
      (21 + 216 * 6 ^ 8) * (κ * pdQ κ ^ 18) + 16 * 6 ^ 8 * (κ * pdQ κ ^ 17) := by
    unfold afdNStar afdSigma
    ring
  have e2 : pdNStar κ (pdQ κ) =
      21 * (κ * pdQ κ) + 456 * 6 ^ 8 * (κ * pdQ κ ^ 18) + 16 * 6 ^ 8 * (κ * pdQ κ ^ 17) := by
    unfold pdNStar pdMStar
    ring
  rw [e1, e2]
  constructor <;> omega

/-- The number of constraints of `afdGamma`. -/
theorem afa_gamma_len (J : Graph) (Qs : List (Finset (Fin J.n))) :
    (afdGamma J Qs).cls.length + (afdGamma J Qs).amo.length ≤ 3 * J.n + 5 * J.m + Qs.length := by
  rw [afdGamma_cls, afdGamma_amo]
  have h1 : (afdVertCl J).length = 3 * J.n := by
    unfold afdVertCl
    rw [List.length_flatMap]
    simp [mul_comm]
  have h2 : (afdEdgeCl J).length ≤ 5 * J.m := by
    unfold afdEdgeCl
    rw [List.length_flatMap]
    calc _ ≤ ((List.finRange J.m).map (fun _ => 5)).sum := by
          apply List.sum_le_sum
          intro e _
          unfold afdEdgeClauses
          dsimp only
          split_ifs <;> simp
      _ = 5 * J.m := by simp [List.sum_replicate, List.map_const', mul_comm]
  have h3 : (afdQCl J Qs).length = Qs.length := by
    unfold afdQCl
    simp
  simp only [List.length_append, List.length_nil]
  omega

/-- The three forms are lists of length at most `3n + m`. -/
theorem afa_forms_len (J : Graph) (ws wm : Fin J.n → ℕ) :
    ∀ a ∈ afdForms J ws wm, a.length ≤ afdVars J := by
  intro a ha
  unfold afdForms at ha
  unfold afdVars
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp <;> omega

/-- One branch costs at most `2 B_st + (N + 2)^9 B_s` when every `count`
query of the branch (on `N ≥ 3n + m` variables, with at most `18N + 18`
literal occurrences and constraints and weights at most `4n + 1`) costs at
most `B_s ≥ 1`. -/
theorem afa_branch_time_le (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph) (k ℓ : ℕ)
    (D : Finset (Fin G.n)) (Nst : ℕ) (J : Graph) (Qs : List (Finset (Fin J.n)))
    (back : Finset (Fin J.n) → Finset (Fin G.n)) (pre : List ℕ) (hQ : ∀ q ∈ Qs, q.card ≤ 2)
    (hV : afdVars J ≤ Nst) (hnm : J.n + J.m ≤ Nst) (hQl : Qs.length ≤ Nst)
    (Bst Bs : ℝ) (hBs : 1 ≤ Bs) (hst : (M.cost (DelOps.step G) : ℝ) ≤ Bst)
    (hcost : ∀ (Γ : Constraints) (ws wm : Fin J.n → ℕ), Γ.VarsLt Nst →
      Γ.occ ≤ 18 * Nst + 18 → Γ.cls.length + Γ.amo.length ≤ 18 * Nst + 18 →
      (∀ v, ws v ≤ 4 * J.n + 1) → (∀ v, wm v ≤ 4 * J.n + 1) →
      (M.cost (DelOps.count Nst Γ (afdForms J ws wm)) : ℝ) ≤ Bs) :
    (((afdBranch G k ℓ D Nst J Qs back pre).time (withTape M ρ) : ℕ) : ℝ) ≤
      2 * Bst + ((Nst : ℝ) + 2) ^ 9 * Bs := by
  have hNN : afaNN Nst J = Nst := max_eq_left hV
  have ht := afa_branch_time M ρ G k ℓ D Nst J Qs back pre
  rw [afa_draws_time, afa_draws_time, hNN] at ht
  obtain ⟨hV', -, -, hocc⟩ := afa_psi_wf Nst J Qs hQ
  rw [hNN] at hV' hocc
  have hlen : (afaPsi Nst J Qs).cls.length + (afaPsi Nst J Qs).amo.length ≤
      3 * J.n + 5 * J.m + Qs.length + Nst := by
    unfold afaPsi
    rw [cons_len_pad]
    have := afa_gamma_len J Qs
    have : afaNN Nst J - afdVars J ≤ Nst := by rw [hNN]; omega
    omega
  have hw : ∀ (i : ℕ) (v : Fin J.n), afaW M ρ (pre ++ [i]) (4 * J.n) J.n v ≤ 4 * J.n + 1 := by
    intro i v
    have := afa_W_le M ρ (pre ++ [i]) (4 * J.n) J.n (by have := v.isLt; omega) v
    omega
  have hxs : ∀ x ∈ afaXs J, x.var < Nst := fun x hx =>
    lt_of_lt_of_le (afa_xs_vars J x hx) (by unfold afdVars at hV; omega)
  have hc0 := hcost (afaPsi Nst J Qs) _ _ hV' (by omega) (by omega) (hw 0) (hw 1)
  have hcr : ∀ jt : ℕ × ℕ, (((countReduce Nst (afaPsi Nst J Qs)
      (afdForms J (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n))
      (fun g => afdOdd J.n (k - D.card) g jt.1 jt.2) (afaXs J)).time (withTape M ρ) : ℕ) : ℝ) ≤
      (2 * J.n : ℝ) * Bs := by
    intro jt
    have h := cr_time M ρ Nst
      (afdForms J (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n))
      (fun g => afdOdd J.n (k - D.card) g jt.1 jt.2) Bs (by linarith) (afaXs J)
      (afaPsi Nst J Qs) hV' hxs
      (fun Γ' h1 h2 h3 => hcost Γ' _ _ h1 (by rw [afa_xs_length] at h2; omega)
        (by rw [afa_xs_length] at h3; omega) (hw 0) (hw 1))
    rw [afa_xs_length] at h
    push_cast at h
    exact h
  have hsum : ((∑ jt ∈ (afdBins ℓ J.n J.m (4 * J.n)).toFinset, (countReduce Nst (afaPsi Nst J Qs)
      (afdForms J (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n))
      (fun g => afdOdd J.n (k - D.card) g jt.1 jt.2) (afaXs J)).time (withTape M ρ) : ℕ) : ℝ) ≤
      (((J.m + 1) * (8 * J.n * J.n + 1) : ℕ) : ℝ) * ((2 * J.n : ℝ) * Bs) := by
    push_cast
    refine le_trans (Finset.sum_le_sum (fun jt _ => hcr jt)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hb := afa_bins_card ℓ J.n J.m (4 * J.n)
    have hb' : (afdBins ℓ J.n J.m (4 * J.n)).toFinset.card ≤ (J.m + 1) * (8 * J.n * J.n + 1) := by
      refine hb.trans (Nat.mul_le_mul (by omega) (le_of_eq (by ring)))
    exact_mod_cast hb'
  have htR := (Nat.cast_le (α := ℝ)).mpr ht
  push_cast at htR
  -- polynomial bookkeeping, with `Y = N + 2`
  have hn : (J.n : ℝ) ≤ (Nst : ℝ) := by exact_mod_cast (by omega : J.n ≤ Nst)
  have hm : (J.m : ℝ) ≤ (Nst : ℝ) := by exact_mod_cast (by omega : J.m ≤ Nst)
  have hn0 : (0 : ℝ) ≤ (J.n : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (J.m : ℝ) := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (Nst : ℝ) + 2 := ⟨_, rfl⟩
  rw [← hY]
  have hY2 : (2 : ℝ) ≤ Y := by rw [hY]; linarith [(Nat.cast_nonneg Nst : (0 : ℝ) ≤ Nst)]
  have hnY : (J.n : ℝ) ≤ Y := by linarith
  have hmY : (J.m : ℝ) + 1 ≤ Y := by linarith
  have hq1 : 8 * (J.n : ℝ) * J.n + 1 ≤ 9 * Y ^ 2 := by nlinarith
  have hpoly : 8 * (J.n : ℝ) * J.n + 1 + ((J.m : ℝ) + 1) * (8 * J.n * J.n + 1) * (2 * J.n) ≤
      Y ^ 9 := by
    have h1 : ((J.m : ℝ) + 1) * (8 * J.n * J.n + 1) ≤ Y * (9 * Y ^ 2) :=
      mul_le_mul hmY hq1 (by positivity) (by linarith)
    have h2 : ((J.m : ℝ) + 1) * (8 * J.n * J.n + 1) * (2 * J.n) ≤ Y * (9 * Y ^ 2) * (2 * Y) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ 5 ≤ Y ^ 5 := pow_le_pow_left₀ (by norm_num) hY2 5
    have h4 : 27 * Y ^ 4 ≤ Y ^ 9 := by
      have e : Y ^ 9 = Y ^ 5 * Y ^ 4 := by ring
      rw [e]
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) 4]
    have h5 : 9 * Y ^ 2 ≤ 9 * Y ^ 4 := by
      have hY1 : (1 : ℝ) ≤ Y ^ 2 := by nlinarith
      have e : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hY1 (by positivity : (0 : ℝ) ≤ Y ^ 2)]
    have h6 : Y * (9 * Y ^ 2) * (2 * Y) = 18 * Y ^ 4 := by ring
    linarith [hq1, h2, h5, h4, h6]
  have hc0' : (M.cost (DelOps.count Nst (afaPsi Nst J Qs)
      (afdForms J (afaW M ρ (pre ++ [0]) (4 * J.n) J.n) (afaW M ρ (pre ++ [1]) (4 * J.n) J.n))) : ℝ)
      ≤ Bs := hc0
  have hdraw : (J.n : ℝ) * (4 * J.n) + (J.n : ℝ) * (4 * J.n) ≤ 8 * (J.n : ℝ) * J.n * Bs := by
    nlinarith [mul_nonneg hn0 hn0]
  have hfin : 8 * (J.n : ℝ) * J.n * Bs + Bs +
      (((J.m : ℝ) + 1) * (8 * J.n * J.n + 1)) * ((2 * J.n : ℝ) * Bs) ≤ Y ^ 9 * Bs := by
    have := mul_le_mul_of_nonneg_right hpoly (by linarith : (0 : ℝ) ≤ Bs)
    nlinarith
  push_cast at hsum
  linarith [htR, hst, hsum, hc0', hdraw, hfin]

/-- A kept branch costs at most `2^{C x} P^C`. -/
theorem afa_br_bnd (M : Model DelOps ℕ) (hM : AFDAdmissible M) :
    ∃ C : ℕ, ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n))
      (F' : afaFT G D B) (pre : List ℕ), k + ℓ + 1 ≤ G.size → afaTupleOK G k ℓ D B →
      F' ∈ afaKept M G k ℓ D B →
      (((afaBranch G k ℓ D B F' pre).time (withTape M ρ) : ℕ) : ℝ) ≤ pdaBnd C G (k + ℓ) := by
  obtain ⟨Cst, hst⟩ := hM.step_cost
  obtain ⟨C0, hcnt⟩ := hM.count_cost 3 18
  obtain ⟨Cb, hCb⟩ := pda_sat_term_bnd (3 * C0) 0
  obtain ⟨c, hc⟩ := pda_N_poly 0
  refine ⟨(Cst + 1) + (9 * c + Cb) + 1, ?_⟩
  intro T ρ G k ℓ D B F' pre hsz hok hF
  have hJs := afa_J_size M hM G k ℓ D B hok F' hF
  have hQl := afa_Qs_length M hM G k ℓ D B hok F' hF
  have hQc := afa_Qs_card M hM G k ℓ D B F' hF
  have hNe := afa_NStar_eq (k + ℓ)
  obtain ⟨hκN, hNp⟩ := afa_NStar_le (k + ℓ)
  have hNp' : afdNStar (k + ℓ) (afdQ (k + ℓ)) ≤ (0 + 1) * pdNStar (k + ℓ) (pdQ (k + ℓ)) + 0 := by
    omega
  have hV : afdVars (afaJ G D B F') ≤ afdNStar (k + ℓ) (afdQ (k + ℓ)) := by
    unfold afdVars
    omega
  have hnm : (afaJ G D B F').n + (afaJ G D B F').m ≤ afdNStar (k + ℓ) (afdQ (k + ℓ)) := by omega
  have hQl' : (afaQs G D B F').length ≤ afdNStar (k + ℓ) (afdQ (k + ℓ)) := by
    have : 6 ^ 8 * afdQ (k + ℓ) ^ 16 * (8 * afdQ (k + ℓ) * (k + ℓ)) =
        6 ^ 8 * afdQ (k + ℓ) ^ 16 * (8 * afdQ (k + ℓ) * (k + ℓ)) := rfl
    have e : 2 * (6 ^ 8 * afdQ (k + ℓ) ^ 16) * (8 * afdQ (k + ℓ) * (k + ℓ)) =
        2 * (6 ^ 8 * afdQ (k + ℓ) ^ 16 * (8 * afdQ (k + ℓ) * (k + ℓ))) := by ring
    omega
  set N := afdNStar (k + ℓ) (afdQ (k + ℓ)) with hNdef
  -- the cost of one `count` query
  have hBs : ∀ (Γ : Constraints) (ws wm : Fin (afaJ G D B F').n → ℕ), Γ.VarsLt N →
      Γ.occ ≤ 18 * N + 18 → Γ.cls.length + Γ.amo.length ≤ 18 * N + 18 →
      (∀ v, ws v ≤ 4 * (afaJ G D B F').n + 1) → (∀ v, wm v ≤ 4 * (afaJ G D B F').n + 1) →
      (M.cost (DelOps.count N Γ (afdForms (afaJ G D B F') ws wm)) : ℝ) ≤
        ((N : ℝ) + 2) ^ (3 * C0) * (2 : ℝ) ^ (((3 * C0 : ℕ) : ℝ) * N / sfun N) := by
    intro Γ ws wm hΓ hO hL hws hwm
    obtain ⟨-, -, -, hf3, hco⟩ := Proved.afdGamma_size (afaJ G D B F') (afaQs G D B F') hQc ws wm
      (4 * (afaJ G D B F').n + 1) (by omega) hws hwm
    have h := hcnt N Γ (afdForms (afaJ G D B F') ws wm) (4 * (afaJ G D B F').n + 1) hΓ hO hL
      (by omega) (fun a ha => (afa_forms_len _ ws wm a ha).trans hV) hco
    have hN2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by have := (Nat.cast_nonneg N : (0:ℝ) ≤ N); linarith
    have hsN : 0 < sfun (N : ℝ) := by
      have := pda_sfun_ge_one (N : ℝ) (Nat.cast_nonneg N); linarith
    have hnN : ((afaJ G D B F').n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (afaJ G D B F').n ≤ N)
    have hp : (((N : ℝ) + 2) * (((4 * (afaJ G D B F').n + 1 : ℕ) : ℝ) + 1)) ^ C0 ≤
        ((N : ℝ) + 2) ^ (3 * C0) := by
      rw [pow_mul, show ((N : ℝ) + 2) ^ 3 = ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ 2 by ring]
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      have : 4 * ((afaJ G D B F').n : ℝ) + 1 + 1 ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have he : (2 : ℝ) ^ ((C0 : ℝ) * N / sfun N) ≤ (2 : ℝ) ^ (((3 * C0 : ℕ) : ℝ) * N / sfun N) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      apply div_le_div_of_nonneg_right _ hsN.le
      nlinarith [(Nat.cast_nonneg C0 : (0:ℝ) ≤ C0), (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    exact h.trans (mul_le_mul hp he (by positivity) (by positivity))
  have hB1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (3 * C0) * (2 : ℝ) ^ (((3 * C0 : ℕ) : ℝ) * N / sfun N) := by
    have hsN : 0 < sfun (N : ℝ) := by
      have := pda_sfun_ge_one (N : ℝ) (Nat.cast_nonneg N); linarith
    have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (3 * C0) := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (((3 * C0 : ℕ) : ℝ) * N / sfun N) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have hbr := afa_branch_time_le M ρ G k ℓ D N (afaJ G D B F') (afaQs G D B F')
    (fromLocal (afaX G D B F')) pre hQc hV hnm hQl' _ _ hB1 (hst G) hBs
  rw [afa_branch_eq]
  -- the bound shape
  have hsat_b := hCb G (k + ℓ) N hsz hκN hNp'
  have hNP := hc G (k + ℓ) N hsz hNp'
  have hY9 : ((N : ℝ) + 2) ^ 9 ≤ pdaBnd (9 * c) G (k + ℓ) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) hNP 9) ?_
    rw [← pow_mul, mul_comm c 9]
    exact (pda_Bnd_basic G (k + ℓ) (9 * c) (9 * c) le_rfl).2.2.1
  have hprod := pda_Bnd_mul G (k + ℓ) (9 * c) Cb _ _ (by positivity) (by positivity) hY9 hsat_b
  have hP2 : (2 : ℝ) ≤ (G.size : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
    linarith
  have hPpos : (0 : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cst := by positivity
  have hPw : 2 * ((G.size : ℝ) + 2) ^ Cst ≤ pdaBnd (Cst + 1) G (k + ℓ) := by
    refine le_trans ?_ (pda_Bnd_basic G (k + ℓ) (Cst + 1) (Cst + 1) le_rfl).2.2.1
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hP2 hPpos]
  have hsum := pda_Bnd_add G (k + ℓ) (Cst + 1) (9 * c + Cb) _ _ hPw hprod
  exact hbr.trans hsum

theorem afa_loop_time_le_m (G : Graph) (A0 D : Finset (Fin G.n)) (q : ℕ)
    (hA0 : G.toM.InPi 0 (univ \ A0)) :
    (markOf G (univ \ A0) (A0 \ D) 0 q).m ≤ G.n :=
  rtr_markValid_m_le G (univ \ A0) (A0 \ D) 0 q _ (aft_markValid G A0 D q hA0)

theorem afa_loop_time_le_succ (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (A0 : Finset (Fin G.n)) (k q ℓ : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ)
    (Sg : ℝ) (hSg : (M.cost (DelOps.step G) : ℝ) ≤ Sg)
    (fuel : ℕ) (D : Finset (Fin G.n)) (R : ℝ) (hR : 0 ≤ R)
    (hm : (markOf G (univ \ A0) (A0 \ D) 0 q).m ≤ G.n)
    (hrec : ∀ D' : Finset (Fin G.n),
      (((trialLoop G univ A0 k q 0 ℓ stop pre fuel D').time (withTape M ρ) : ℕ) : ℝ) ≤ R) :
    (((trialLoop G univ A0 k q 0 ℓ stop pre (fuel + 1) D).time (withTape M ρ) : ℕ) : ℝ) ≤
      Sg + ((G.n : ℝ) + G.m + 2) + R := by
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
  · by_cases hq : q * (k + (A0 \ D).card + ℓ) < (markOf G (univ \ A0) (A0 \ D) 0 q).m
    · have hom : 1 ≤ (markOf G (univ \ A0) (A0 \ D) 0 q).m :=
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

-- proof of `afa_loop_time_le` by claude-haiku (fallback, compile round 1)
/-- The bound on the loop of the structural trial: each round is a `step`
and two draws from ranges of at most `n` and `m` values.
Proof: induction on `fuel` (generalizing `D`); `simp [trialLoop, Prog.time_bind]`;
`split_ifs`; the first draw costs `o.m ≤ n` (`rtr_markOf_valid` with
`hA0` and `Disjoint (univ \ A0) (A0 \ D)`, `rtr_markValid_m_le`; the range is
`o.m - 1` and costs `o.m - 1 + 1`), the second at most `m + 1`
(`rtr_list_length_le`); the `match` on the drawn edge, the IH. -/
theorem afa_loop_time_le (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (G : Graph)
    (A0 : Finset (Fin G.n)) (k q ℓ : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ)
    (Sg : ℝ) (hSg : (M.cost (DelOps.step G) : ℝ) ≤ Sg) (hA0 : G.toM.InPi 0 (univ \ A0)) :
    ∀ (fuel : ℕ) (D : Finset (Fin G.n)),
      (((trialLoop G univ A0 k q 0 ℓ stop pre fuel D).time (withTape M ρ) : ℕ) : ℝ) ≤
        fuel * (Sg + G.n + G.m + 2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro D
    simp [trialLoop]
  | succ f ih =>
    intro D
    have hm := afa_loop_time_le_m G A0 D q hA0
    have hSg0 : (0 : ℝ) ≤ Sg := le_trans (Nat.cast_nonneg _) hSg
    have hpos : (0 : ℝ) ≤ Sg + G.n + G.m + 2 := by
      have := (Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)
      have := (Nat.cast_nonneg G.m : (0 : ℝ) ≤ G.m)
      linarith
    have hR : (0 : ℝ) ≤ (f : ℝ) * (Sg + G.n + G.m + 2) := mul_nonneg (Nat.cast_nonneg _) hpos
    have h := afa_loop_time_le_succ M ρ G A0 k q ℓ stop pre Sg hSg f D
      ((f : ℝ) * (Sg + G.n + G.m + 2)) hR hm ih
    have hsplit : ((f + 1 : ℕ) : ℝ) * (Sg + G.n + G.m + 2) =
        (Sg + G.n + G.m + 2) + (f : ℝ) * (Sg + G.n + G.m + 2) := by
      push_cast
      ring
    linarith [h, hsplit]


/-- The structural trial costs at most `2^{C x} P^C`. -/
theorem afa_struct_bnd (M : Model DelOps ℕ) (hM : AFDAdmissible M) :
    ∃ C : ℕ, ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (k ℓ : ℕ) (A0 : Finset (Fin G.n)) (pre : List ℕ),
      G.toM.InPi 0 (univ \ A0) → k + ℓ + 1 ≤ G.size →
      (((structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
        (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre).time (withTape M ρ) : ℕ) : ℝ) ≤
        pdaBnd C G (k + ℓ) := by
  obtain ⟨Cst, hCst⟩ := hM.step_cost
  refine ⟨Cst + 3, ?_⟩
  intro T ρ G k ℓ A0 pre hA0 hsz
  have hT := afa_loop_time_le M ρ G A0 k (afdQ (k + ℓ)) ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) pre (((G.size : ℝ) + 2) ^ Cst) (hCst G) hA0 (k + 2) ∅
  have hB := (pda_Bnd_basic G (k + ℓ) (Cst + 3) (Cst + 3) le_rfl).2.2.1
  have hsz' : (G.n : ℝ) + G.m = (G.size : ℝ) := by
    unfold Graph.size
    push_cast
    ring
  have hk' : (k : ℝ) + 1 ≤ (G.size : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ G.size)
  have hn0 : (0 : ℝ) ≤ (G.size : ℝ) := Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (G.size : ℝ) + 2 := ⟨_, rfl⟩
  rw [← hP] at hB hT
  have hP2 : (2 : ℝ) ≤ P := by linarith
  have hR0 : (1 : ℝ) ≤ P ^ Cst := one_le_pow₀ (by linarith)
  have hX : P ^ Cst + G.n + G.m + 2 ≤ P ^ Cst + P := by linarith
  have hk2 : ((k + 2 : ℕ) : ℝ) ≤ P := by
    push_cast
    linarith
  have hL : ((k + 2 : ℕ) : ℝ) * (P ^ Cst + G.n + G.m + 2) ≤ P * (P ^ Cst + P) :=
    mul_le_mul hk2 hX (by positivity) (by linarith)
  have key : P * (P ^ Cst + P) ≤ P ^ (Cst + 3) := by
    have e : P ^ (Cst + 3) = P * P * P * P ^ Cst := by ring
    rw [e]
    have h3 : 0 ≤ P * P * P - P := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ P) (by nlinarith : (0 : ℝ) ≤ P * P - 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR0) h3]
  exact le_trans hT (le_trans hL (le_trans key hB))

/-- `h / 2^j ≤ 16 x` for a tuple (`2^j = q²`, `h ≤ 8qκ`). -/
theorem afa_h_div_le (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) :
    (afaHh k ℓ D B : ℝ) / 2 ^ (2 * Nat.log 2 (afdQ (k + ℓ))) ≤ 16 * pdaX (k + ℓ) := by
  have hH : (afaHh k ℓ D B : ℝ) ≤ 8 * (afdQ (k + ℓ) : ℝ) * ((k + ℓ : ℕ) : ℝ) := by
    exact_mod_cast afa_h_le G k ℓ D B hok
  have hq : (32 : ℝ) ≤ (afdQ (k + ℓ) : ℝ) := by exact_mod_cast aft_afdQ_ge (k + ℓ)
  have hkq := pda_kq_le (k + ℓ)
  rw [← afa_Q_eq] at hkq
  rw [afa_two_pow_j]
  calc (afaHh k ℓ D B : ℝ) / (afdQ (k + ℓ) : ℝ) ^ 2
        ≤ (8 * (afdQ (k + ℓ) : ℝ) * ((k + ℓ : ℕ) : ℝ)) / (afdQ (k + ℓ) : ℝ) ^ 2 := by gcongr
    _ = 8 * (((k + ℓ : ℕ) : ℝ) / (afdQ (k + ℓ) : ℝ)) := by field_simp
    _ ≤ 8 * (2 * pdaX (k + ℓ)) := by gcongr
    _ = 16 * pdaX (k + ℓ) := by ring

/-- At most `2^{16 x}` kept families. -/
theorem afa_kept_len_bnd (M : Model DelOps ℕ) (hM : AFDAdmissible M) (G : Graph) (k ℓ : ℕ)
    (D B : Finset (Fin G.n)) (hok : afaTupleOK G k ℓ D B) :
    ((afaKept M G k ℓ D B).length : ℝ) ≤ pdaBnd 16 G (k + ℓ) := by
  have hs := (afa_fams_spec M hM G k ℓ D B).1
  have hB : (2 : ℝ) ^ (16 * pdaX (k + ℓ)) ≤ pdaBnd 16 G (k + ℓ) := by
    have := (pda_Bnd_basic G (k + ℓ) 16 16 le_rfl).2.2.2
    push_cast at this
    exact this
  unfold afaKept
  calc (((afaFams M G k ℓ D B).filter _).length : ℝ) ≤ ((afaFams M G k ℓ D B).length : ℝ) := by
        exact_mod_cast List.length_filter_le _ _
    _ ≤ (2 : ℝ) ^ ((afaHh k ℓ D B : ℝ) / 2 ^ (2 * Nat.log 2 (afdQ (k + ℓ)))) := hs
    _ ≤ (2 : ℝ) ^ (16 * pdaX (k + ℓ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (afa_h_div_le G k ℓ D B hok)
    _ ≤ pdaBnd 16 G (k + ℓ) := hB

/-- The argument of the sparsifier's cost is at most `P^9`. -/
theorem afa_sparsify_arg_le (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n))
    (hsz : k + ℓ + 1 ≤ G.size) (hok : afaTupleOK G k ℓ D B) :
    ((afaFam G D B).card : ℝ) + ((afaFam G D B).biUnion id).card + afaHh k ℓ D B +
      (2 * Nat.log 2 (afdQ (k + ℓ)) : ℕ) + 2 ≤ ((G.size : ℝ) + 2) ^ 9 := by
  have hc := afa_family_card_le (afaShort G D B).toM (afaShort G D B).verts B
  have hce : Fintype.card {e // e ∈ (afaShort G D B).edges} ≤ G.m := by
    have h1 := Fintype.card_subtype_le (fun e : Fin G.m => e ∈ (afaShort G D B).edges)
    rwa [Fintype.card_fin] at h1
  have hFn : (afaFam G D B).card ≤ (G.size + 1) ^ 3 := by
    refine hc.trans (Nat.pow_le_pow_left ?_ 3)
    rw [Fintype.card_fin]
    unfold Graph.size
    omega
  have hFsets : ∀ A ∈ afaFam G D B, A.card ≤ 3 := fun A hA =>
    (MGraph.Proved.family_form (afaShort G D B).toM (afaShort G D B).verts B A hA).1
  have hU : (((afaFam G D B).biUnion id).card : ℝ) ≤ 3 * ((afaFam G D B).card : ℝ) := by
    have := afa_biUnion_card_le (afaFam G D B) hFsets
    exact_mod_cast this
  have hF : ((afaFam G D B).card : ℝ) ≤ ((G.size : ℝ) + 1) ^ 3 := by exact_mod_cast hFn
  have hH := afa_h_le G k ℓ D B hok
  have hqN : afdQ (k + ℓ) ≤ k + ℓ + 32 := pda_pdQ_le (k + ℓ)
  have hj : 2 * Nat.log 2 (afdQ (k + ℓ)) ≤ 2 * afdQ (k + ℓ) := by
    have := Nat.log_le_self 2 (afdQ (k + ℓ))
    omega
  have hkS : (((k + ℓ : ℕ) : ℝ) + 1) ≤ (G.size : ℝ) := by exact_mod_cast hsz
  have hqS : ((afdQ (k + ℓ) : ℕ) : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) + 32 := by exact_mod_cast hqN
  have hhR : ((afaHh k ℓ D B : ℕ) : ℝ) ≤ 8 * (afdQ (k + ℓ) : ℝ) * ((k + ℓ : ℕ) : ℝ) := by
    exact_mod_cast hH
  have hjR : ((2 * Nat.log 2 (afdQ (k + ℓ)) : ℕ) : ℝ) ≤ 2 * (afdQ (k + ℓ) : ℝ) := by
    exact_mod_cast hj
  have hS0 : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ (afdQ (k + ℓ) : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) := by positivity
  have hkq : (afdQ (k + ℓ) : ℝ) * ((k + ℓ : ℕ) : ℝ) ≤ ((G.size : ℝ) + 32) * (G.size : ℝ) :=
    mul_le_mul (by linarith) (by linarith) hk0 (by linarith)
  have hfin : ((afaFam G D B).card : ℝ) + (((afaFam G D B).biUnion id).card : ℝ)
      + (afaHh k ℓ D B : ℝ) + ((2 * Nat.log 2 (afdQ (k + ℓ)) : ℕ) : ℝ) + 2 ≤
      4 * ((G.size : ℝ) + 1) ^ 3 + 8 * (((G.size : ℝ) + 32) * (G.size : ℝ))
        + 2 * ((G.size : ℝ) + 32) + 2 := by nlinarith
  have final : 4 * ((G.size : ℝ) + 1) ^ 3 + 8 * (((G.size : ℝ) + 32) * (G.size : ℝ))
      + 2 * ((G.size : ℝ) + 32) + 2 ≤ ((G.size : ℝ) + 2) ^ 9 := by
    nlinarith [pow_nonneg hS0 2, pow_nonneg hS0 3, pow_nonneg hS0 4, pow_nonneg hS0 5,
      pow_nonneg hS0 6, pow_nonneg hS0 7, pow_nonneg hS0 8, pow_nonneg hS0 9]
  linarith [hfin, final]

/-- The sparsifier costs at most `2^{C x} P^C` on a tuple. -/
theorem afa_sparsify_bnd (M : Model DelOps ℕ) (hM : AFDAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k ℓ : ℕ) (D B : Finset (Fin G.n)),
      k + ℓ + 1 ≤ G.size → afaTupleOK G k ℓ D B →
      (M.cost (DelOps.sparsify (afaFam G D B) (afaHh k ℓ D B) (2 * Nat.log 2 (afdQ (k + ℓ)))) : ℝ)
        ≤ pdaBnd C G (k + ℓ) := by
  obtain ⟨Csp, hsp⟩ := hM.sparsify_cost
  refine ⟨16 + 9 * Csp + 1, ?_⟩
  intro G k ℓ D B hsz hok
  have hFsets : ∀ A ∈ afaFam G D B, A.card ≤ 3 := fun A hA =>
    (MGraph.Proved.family_form (afaShort G D B).toM (afaShort G D B).verts B A hA).1
  have hc := hsp _ (afaFam G D B) (afaHh k ℓ D B) (2 * Nat.log 2 (afdQ (k + ℓ))) hFsets
  have harg := afa_sparsify_arg_le G k ℓ D B hsz hok
  have hpos : (0 : ℝ) ≤ ((afaFam G D B).card : ℝ) + ((afaFam G D B).biUnion id).card
      + afaHh k ℓ D B + ((2 * Nat.log 2 (afdQ (k + ℓ)) : ℕ) : ℝ) + 2 := by positivity
  have hw : (((afaFam G D B).card : ℝ) + ((afaFam G D B).biUnion id).card
      + afaHh k ℓ D B + ((2 * Nat.log 2 (afdQ (k + ℓ)) : ℕ) : ℝ) + 2) ^ Csp ≤
        pdaBnd (9 * Csp) G (k + ℓ) := by
    refine le_trans (pow_le_pow_left₀ hpos harg Csp) ?_
    rw [← pow_mul]
    exact (pda_Bnd_basic G (k + ℓ) (9 * Csp) (9 * Csp) le_rfl).2.2.1
  have hu : (2 : ℝ) ^ ((afaHh k ℓ D B : ℝ) / 2 ^ (2 * Nat.log 2 (afdQ (k + ℓ)))) ≤
      pdaBnd 16 G (k + ℓ) := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (afa_h_div_le G k ℓ D B hok)) ?_
    have := (pda_Bnd_basic G (k + ℓ) 16 16 le_rfl).2.2.2
    push_cast at this
    exact this
  have hmul := pda_Bnd_mul G (k + ℓ) 16 (9 * Csp) _ _ (by positivity) (by positivity) hu hw
  have hmono := (pda_Bnd_basic G (k + ℓ) (16 + 9 * Csp) (16 + 9 * Csp + 1) (by omega)).1
  have h2 := le_trans hmul hmono
  refine le_trans hc ?_
  convert h2

/-- One trial costs at most `2^{C x} P^C`. -/
theorem afa_trial_bnd (M : Model DelOps ℕ) (hM : AFDAdmissible M) :
    ∃ C : ℕ, ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (k ℓ : ℕ) (A0 : Finset (Fin G.n)) (pre : List ℕ),
      G.toM.InPi 0 (univ \ A0) → A0.card ≤ 2 * (k + ℓ) → k + ℓ + 1 ≤ G.size →
      (((afdOneTrial G k ℓ A0 pre).time (withTape M ρ) : ℕ) : ℝ) ≤ pdaBnd C G (k + ℓ) := by
  obtain ⟨C1, hstruct⟩ := afa_struct_bnd M hM
  obtain ⟨C2, hbrb⟩ := afa_br_bnd M hM
  obtain ⟨C3, hspb⟩ := afa_sparsify_bnd M hM
  obtain ⟨Cst, hst⟩ := hM.step_cost
  refine ⟨C1 + (Cst + (C3 + (16 + C2) + 1) + 1) + 1, ?_⟩
  intro T ρ G k ℓ A0 pre hA0 hcard hsz
  have hS := hstruct T ρ G k ℓ A0 (pre ++ [0]) hA0 hsz
  have h0 : 0 ≤ pdaBnd C2 G (k + ℓ) :=
    le_trans zero_le_one (pda_Bnd_basic G (k + ℓ) C2 C2 le_rfl).2.1
  have hstep : ((M.cost (DelOps.step G) : ℕ) : ℝ) ≤ pdaBnd Cst G (k + ℓ) :=
    le_trans (hst G) (pda_Bnd_basic G (k + ℓ) Cst Cst le_rfl).2.2.1
  have hmono := (pda_Bnd_basic G (k + ℓ) C1 (C1 + (Cst + (C3 + (16 + C2) + 1) + 1) + 1)
    (by omega)).1
  rw [afa_trial_eq]
  simp only [Prog.time_bind]
  generalize hres : (structTrial G univ A0 k (afdQ (k + ℓ)) 0 ℓ
    (fun D => G.toM.excess (univ \ D) ≤ ℓ) (pre ++ [0])).eval (withTape M ρ) = r
  have hTr := (Proved.afd_trial M G k ℓ A0 (pre ++ [0]) hA0 hcard).1 T ρ
  rw [hres] at hTr
  cases r with
  | fail =>
    simp only [Prog.time_pure, add_zero]
    linarith
  | sol D =>
    simp only [Prog.time_pure, add_zero]
    linarith
  | tuple D B =>
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := hTr
    have hok : afaTupleOK G k ℓ D B := ⟨h1, h2, h3, h4, h5⟩
    have hsp := hspb G k ℓ D B hsz hok
    have hfs : (((firstSome ((List.range (afaKept M G k ℓ D B).length).zip (afaKept M G k ℓ D B))
        (fun bF => afaBranch G k ℓ D B bF.2 (pre ++ [1, bF.1]))).time (withTape M ρ) : ℕ) : ℝ)
        ≤ pdaBnd (16 + C2) G (k + ℓ) := by
      refine le_trans (pda_firstSome_time_le (withTape M ρ) _ _ (pdaBnd C2 G (k + ℓ)) h0
        (fun bF hbF => hbrb T ρ G k ℓ D B bF.2 (pre ++ [1, bF.1]) hsz hok
          (List.of_mem_zip hbF).2)) ?_
      have hlen : ((List.range (afaKept M G k ℓ D B).length).zip (afaKept M G k ℓ D B)).length =
          (afaKept M G k ℓ D B).length := by simp
      rw [hlen]
      exact pda_Bnd_mul G (k + ℓ) 16 C2 _ _ (Nat.cast_nonneg _) h0
        (afa_kept_len_bnd M hM G k ℓ D B hok) le_rfl
    have hsum1 := pda_Bnd_add G (k + ℓ) C3 (16 + C2) _ _ hsp hfs
    have hsum2 := pda_Bnd_add G (k + ℓ) Cst (C3 + (16 + C2) + 1) _ _ hstep hsum1
    have hsum3 := pda_Bnd_add G (k + ℓ) C1 (Cst + (C3 + (16 + C2) + 1) + 1) _ _ hS hsum2
    have hPT := afa_phase_time M ρ G k ℓ D B pre
    simp only [Prog.time_pure, add_zero]
    rw [hPT]
    push_cast
    linarith [hsum3]

/-- The number of trials is at most `2^{24 x} P^{24}`. -/
theorem afa_trials_bnd (G : Graph) (k ℓ : ℕ) : (afdTrials k ℓ : ℝ) ≤ pdaBnd 24 G (k + ℓ) := by
  have h1 := afa_trials_le k ℓ
  have hkq := pda_kq_le (k + ℓ)
  rw [← afa_Q_eq] at hkq
  have hq : (0 : ℝ) < (afdQ (k + ℓ) : ℝ) := by
    have := aft_afdQ_ge (k + ℓ)
    exact_mod_cast (by omega : 0 < afdQ (k + ℓ))
  have hk : (k : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + ℓ)
  have he : 9 * (k : ℝ) / afdQ (k + ℓ) ≤ 24 * pdaX (k + ℓ) := by
    have : 9 * (k : ℝ) / afdQ (k + ℓ) ≤ 9 * (((k + ℓ : ℕ) : ℝ) / afdQ (k + ℓ)) := by
      rw [mul_div_assoc]
      gcongr
    have hx := pda_x_nonneg (k + ℓ)
    linarith
  have h2 : (2 : ℝ) ^ (9 * (k : ℝ) / afdQ (k + ℓ)) ≤ (2 : ℝ) ^ (24 * pdaX (k + ℓ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hP2 : (2 : ℝ) ≤ (G.size : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
    linarith
  have h5 : (5 : ℝ) ≤ ((G.size : ℝ) + 2) ^ 24 := by
    have := pow_le_pow_left₀ (by norm_num) hP2 24
    norm_num at this
    linarith
  have hB : pdaBnd 24 G (k + ℓ) = (2 : ℝ) ^ (24 * pdaX (k + ℓ)) * ((G.size : ℝ) + 2) ^ 24 := by
    unfold pdaBnd
    norm_num
  rw [hB]
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (24 * pdaX (k + ℓ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 hX0]

/-- `|subdivide G| ≤ 3|I|`. -/
theorem afa_subdivide_size (G : Graph) : (FVSAlg.subdivide G).size ≤ 3 * G.size := by
  simp only [FVSAlg.subdivide, Graph.size]
  omega

/-- The cost of `afd` is at most `2^{C x} P^C` for every tape. -/
theorem afa_afd_bnd (M : Model DelOps ℕ) (hM : AFDAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k ℓ T : ℕ) (ρ : Tape T),
      (((afd G k ℓ).time (withTape M ρ) : ℕ) : ℝ) ≤ pdaBnd C G (k + ℓ) := by
  obtain ⟨Cst, hst⟩ := hM.step_cost
  obtain ⟨Ca, ha⟩ := hM.approx_cost
  obtain ⟨Ctr, htr⟩ := afa_trial_bnd M hM
  refine ⟨Cst + ((2 * Ca) + (Cst + (24 + Ctr) + 1) + 1) + 1, ?_⟩
  intro G k ℓ T ρ
  have hS0 : (0 : ℝ) ≤ (G.size : ℝ) := by positivity
  have hstep : ((M.cost (DelOps.step G) : ℕ) : ℝ) ≤ pdaBnd Cst G (k + ℓ) :=
    le_trans (hst G) (pda_Bnd_basic G (k + ℓ) Cst Cst le_rfl).2.2.1
  have happ : ((M.cost (DelOps.approx (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G)) : ℕ) : ℝ)
      ≤ pdaBnd (2 * Ca) G (k + ℓ) := by
    refine le_trans (ha _ _) ?_
    have hsub := (Nat.cast_le (α := ℝ)).mpr (afa_subdivide_size G)
    push_cast at hsub
    have h1 : ((FVSAlg.subdivide G).size : ℝ) + 2 ≤ ((G.size : ℝ) + 2) ^ 2 := by nlinarith
    refine le_trans (pow_le_pow_left₀ (by positivity) h1 Ca) ?_
    rw [← pow_mul]
    exact (pda_Bnd_basic G (k + ℓ) (2 * Ca) (2 * Ca) le_rfl).2.2.1
  have hT0 : 0 ≤ pdaBnd Ctr G (k + ℓ) :=
    le_trans zero_le_one (pda_Bnd_basic G (k + ℓ) Ctr Ctr le_rfl).2.1
  have hZ0 : (0 : ℝ) ≤ pdaBnd (24 + Ctr) G (k + ℓ) :=
    le_trans zero_le_one (pda_Bnd_basic G (k + ℓ) (24 + Ctr) (24 + Ctr) le_rfl).2.1
  have hmain : ∀ F : ℝ, F ≤ pdaBnd (24 + Ctr) G (k + ℓ) →
      ((M.cost (DelOps.step G) : ℕ) : ℝ) +
        (((M.cost (DelOps.approx (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G)) : ℕ) : ℝ) +
          ((M.cost (DelOps.step G) : ℕ) : ℝ) + F) ≤
        pdaBnd (Cst + ((2 * Ca) + (Cst + (24 + Ctr) + 1) + 1) + 1) G (k + ℓ) := by
    intro F hF
    have hA := pda_Bnd_add G (k + ℓ) Cst (24 + Ctr) _ _ hstep hF
    have hB := pda_Bnd_add G (k + ℓ) (2 * Ca) (Cst + (24 + Ctr) + 1) _ _ happ hA
    have hC := pda_Bnd_add G (k + ℓ) Cst _ _ _ hstep hB
    linarith
  have hearly : ((M.cost (DelOps.step G) : ℕ) : ℝ) ≤
      pdaBnd (Cst + ((2 * Ca) + (Cst + (24 + Ctr) + 1) + 1) + 1) G (k + ℓ) :=
    hstep.trans (pda_Bnd_basic G (k + ℓ) Cst _ (by omega)).1
  rw [afa_afd_time_eq]
  split_ifs with h1 h2 h3 h4 h5
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; exact (hmain 0 hZ0).trans_eq' (by ring)
  · push_cast; exact (hmain 0 hZ0).trans_eq' (by ring)
  · have hex := afa_excess_le_edges G.toM univ
    have hm : (G.toM.edgesIn univ).card ≤ G.m := (Finset.card_le_univ _).trans (by simp)
    have hsz : k + ℓ + 1 ≤ G.size := by
      unfold Graph.size
      omega
    have hF := pda_firstSome_time_le (withTape M ρ) (List.range (afdTrials k ℓ))
      (fun t => afdOneTrial G k ℓ (afaA0 M G) [t]) (pdaBnd Ctr G (k + ℓ)) hT0
      (fun t _ => htr T ρ G k ℓ (afaA0 M G) [t] (afa_A0_forest M hM G) (by omega) hsz)
    rw [List.length_range] at hF
    have hF2 := pda_Bnd_mul G (k + ℓ) 24 Ctr _ _ (Nat.cast_nonneg _) hT0 (afa_trials_bnd G k ℓ)
      le_rfl
    push_cast
    exact hmain _ (hF.trans hF2)

/-! ## The target -/

namespace Proved

/-- `thm:afd`. For every admissible model (`thm:ringcsp`, `thm:sparsify`,
Bafna–Berman–Fujito, polynomial `step`) and assuming the isolation lemma
(proved as `isolationLemma_holds`), the algorithm `afd`
* outputs `none` or a set `S` with `|S| ≤ k` and `ex(G - S) ≤ ℓ`, for every
  tape (so on a NO instance it outputs `none` for every tape);
* on a YES instance outputs a solution on at least `2/3` of the long enough
  tapes;
* costs at most `2^{C κ / s(κ)^{1/19}} (|I| + 2)^C` for every tape, with
  `κ = k + ℓ` and `s(κ) = √(log₂(κ+2))`, i.e.
  `2^{O(κ / (log κ)^{1/38})} |I|^{O(1)}`. -/
theorem afd_correct_and_time (M : Model DelOps ℕ) (hM : AFDAdmissible M)
    (hiso : IsolationLemma) :
    ∃ C : ℕ, ∀ (G : Graph) (k ℓ : ℕ),
      (∀ (T : ℕ) (ρ : Tape T),
        match (afd G k ℓ).eval (withTape M ρ) with
        | none => True
        | some S => G.IsAFDSol k ℓ S) ∧
      ((∃ S, G.IsAFDSol k ℓ S) →
        ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
          tapeProb T (fun ρ => (afd G k ℓ).eval (withTape M ρ) ≠ none)) ∧
      (∀ (T : ℕ) (ρ : Tape T),
        (((afd G k ℓ).time (withTape M ρ) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * ((k + ℓ : ℕ) : ℝ) / sfun ((k + ℓ : ℕ) : ℝ) ^ ((1 : ℝ) / 19)) *
            ((G.size : ℝ) + 2) ^ C) := by
  obtain ⟨C, hC⟩ := afa_afd_bnd M hM
  refine ⟨C, fun G k ℓ => ⟨fun T ρ => afa_afd_sound M hM G k ℓ T ρ,
    afa_afd_prob M hM hiso G k ℓ, fun T ρ => ?_⟩⟩
  rw [← pda_bnd_target]
  exact hC G k ℓ T ρ

end Proved


end SubexpDeletion
