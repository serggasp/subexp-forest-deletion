module

public import SubexpDeletion.Proofs.RpvcHelpers

@[expose] public section

/-!
# `cor:rpvc` (`RPVC.lean`): main argument and the restated targets

* The `Graph` facts (`isRPathCover_three_iff`, `rpathFamily_*`) are assembled
  from `RpvcHelpers.lean`.
* `rpvc r G k` makes `1 + n^r` queries `step G` and one query
  `hs r n (rpathFamily G r) k` (`rpvRpvc_eval`, `rpvRpvc_time`); the answer is
  correct by `hs_correct` and `rpathFamily_hit_iff` (`rpvRpvc_correct`), and the
  three cost terms each fit in `2^{P hsExp k} (|I| + 2)^P` with
  `P = Ch (r + 2) + r + Cs`.
* A model answering `hs` by classical choice at cost 0 is admissible
  (`rpvModel_admissible`).
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

namespace Graph

namespace Proved

theorem isRPathCover_three_iff (G : Graph) (S : Finset (Fin G.n)) :
    G.IsRPathCover 3 S ↔ G.IsP3Cover S := by
  exact ⟨rpvCover_three_mp G S, rpvCover_three_mpr G S⟩

theorem rpathFamily_card (G : Graph) (r : ℕ) : ∀ s ∈ G.rpathFamily r, s.card = r := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := (rpvFamily_mem G r s).1 hs
  exact rpvImage_card_of_injective p hp.1

theorem rpathFamily_length_le (G : Graph) (r : ℕ) : (G.rpathFamily r).length ≤ G.n ^ r := by
  rw [rpvFamily_length_eq]
  exact rpvFilter_card_le G r

theorem rpathFamily_hit_iff (G : Graph) (r : ℕ) (S : Finset (Fin G.n)) :
    (∀ s ∈ G.rpathFamily r, (S ∩ s).Nonempty) ↔ G.IsRPathCover r S := by
  constructor
  · intro h p hp
    exact (rpvInter_image_nonempty S p).1 (h _ ((rpvFamily_mem G r _).2 ⟨p, hp, rfl⟩))
  · intro h s hs
    obtain ⟨p, hp, rfl⟩ := (rpvFamily_mem G r s).1 hs
    exact (rpvInter_image_nonempty S p).2 (h p hp)

end Proved

end Graph

/-! ## Evaluation and cost of `rpvc` -/

/-- `stepEach` makes one `step G` per list element.
Proof: induction on `l`; `nil`: `simp [RPVCAlg.stepEach]`; `cons`:
`simp [RPVCAlg.stepEach, Prog.time_bind, ih]` and `ring`/`add_mul`. -/
theorem rpvStepEach_time (M : Model RPVCOps ℕ) (G : Graph) {α : Type} (l : List α) :
    (RPVCAlg.stepEach G l).time M = l.length * M.cost (RPVCOps.step G) := by
  induction l with
  | nil => simp [RPVCAlg.stepEach]
  | cons x xs ih =>
    simp [RPVCAlg.stepEach, Prog.time_bind, ih]
    ring

/-- There are `n^r` sequences `Fin r → Fin n`.
Proof: `Finset.length_toList`, `Finset.card_univ`, `Fintype.card_fun`
(or `Fintype.card_pi`), `Fintype.card_fin`; `simp` should do it. -/
theorem rpvUniv_toList_length (G : Graph) (r : ℕ) :
    (univ : Finset (Fin r → Fin G.n)).toList.length = G.n ^ r := by
  simp

/-- `rpvc` returns the answer of its `hs` query.
Proof: `simp [rpvc, Prog.eval_bind]` (the earlier queries return `()`). -/
theorem rpvRpvc_eval (M : Model RPVCOps ℕ) (r : ℕ) (G : Graph) (k : ℕ) :
    (rpvc r G k).eval M = M.evalQuery (RPVCOps.hs r G.n (G.rpathFamily r) k) := by
  simp [rpvc]

/-- The cost of `rpvc`: one `step G`, then `n^r` more, then the `hs` query.
Proof: `simp only [rpvc, Prog.time_bind, Prog.time_lift]`, then
`rpvStepEach_time`, `rpvUniv_toList_length`. -/
theorem rpvRpvc_time (M : Model RPVCOps ℕ) (r : ℕ) (G : Graph) (k : ℕ) :
    (rpvc r G k).time M = M.cost (RPVCOps.step G) + G.n ^ r * M.cost (RPVCOps.step G) +
      M.cost (RPVCOps.hs r G.n (G.rpathFamily r) k) := by
  simp only [rpvc, Prog.time_bind, Prog.time_lift, rpvStepEach_time, rpvUniv_toList_length,
    add_assoc]

-- proof of `rpvFamily_card_le` by claude-haiku (fallback, compile round 1)
/-- The `r`-path family has sets of size at most `r`:
`le_of_eq (Graph.Proved.rpathFamily_card G r s hs)`. -/
theorem rpvFamily_card_le (G : Graph) (r : ℕ) : ∀ s ∈ G.rpathFamily r, s.card ≤ r := by
  intro s hs
  exact le_of_eq (Graph.Proved.rpathFamily_card G r s hs)

-- proof of `rpvHSYes_iff` by claude-haiku (fallback, compile round 1)
/-- The Hitting Set instance is equivalent to `r`-Path Vertex Cover.
Proof: unfold `HSYes` and `Graph.RPVCYes`; for each `X`, rewrite the hitting
condition with `Graph.Proved.rpathFamily_hit_iff G r X`
(`exists_congr`, `and_congr_right`). -/
theorem rpvHSYes_iff (G : Graph) (r k : ℕ) :
    HSYes G.n (G.rpathFamily r) k ↔ G.RPVCYes r k := by
  unfold HSYes Graph.RPVCYes
  refine exists_congr fun X => and_congr_right fun _ => ?_
  exact Graph.Proved.rpathFamily_hit_iff G r X

-- proof of `rpvRpvc_correct` by claude-haiku (fallback, compile round 1)
/-- Correctness: `rpvRpvc_eval`, then `hM.hs_correct r G.n _ k (rpvFamily_card_le G r)`
and `rpvHSYes_iff`. -/
theorem rpvRpvc_correct (M : Model RPVCOps ℕ) (hM : RPVCAdmissible M) (r : ℕ) (G : Graph)
    (k : ℕ) : (rpvc r G k).eval M = true ↔ G.RPVCYes r k := by
  rw [rpvRpvc_eval, hM.hs_correct r G.n _ k (rpvFamily_card_le G r), rpvHSYes_iff]

-- proof of `rpvSteps_le` by claude-haiku (fallback, compile round 1)
/-- The `n^r` extra steps: if `n ≤ S`, `0 ≤ c ≤ (S + 2)^Cs`, then
`n^r · c ≤ (S + 2)^(r + Cs)`.
Proof: `n^r ≤ (S+2)^r` (`pow_le_pow_left₀`, cast `n ≤ S + 2`), then
`mul_le_mul` and `pow_add`. -/
theorem rpvSteps_le {n S r Cs : ℕ} {c : ℝ} (hn : n ≤ S) (hc0 : 0 ≤ c)
    (hc : c ≤ ((S : ℝ) + 2) ^ Cs) :
    ((n : ℝ) ^ r) * c ≤ ((S : ℝ) + 2) ^ (r + Cs) := by
  have hnS : (n : ℝ) ≤ (S : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (S : ℝ) + 2 := by linarith
  have h0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h2 : (n : ℝ) ^ r ≤ ((S : ℝ) + 2) ^ r := pow_le_pow_left₀ h0 h1 r
  calc ((n : ℝ) ^ r) * c ≤ (((S : ℝ) + 2) ^ r) * (((S : ℝ) + 2) ^ Cs) :=
        mul_le_mul h2 hc hc0 (by positivity)
    _ = ((S : ℝ) + 2) ^ (r + Cs) := by rw [pow_add]

-- proof of `rpvN_le_size` by claude-haiku (fallback, compile round 1)
/-- `G.n ≤ G.size`: `Graph.size` is `n + m`; `Nat.le_add_right`. -/
theorem rpvN_le_size (G : Graph) : G.n ≤ G.size := by
  unfold Graph.size
  exact Nat.le_add_right _ _

-- proof of `rpvRpvc_time_le` by claude-haiku (fallback, compile round 1)
/-- The time bound for fixed constants. With `P = Ch (r + 2) + r + Cs`:
the first step is `≤ (S+2)^Cs ≤ B(P)` (`rpvPoly_le_bound`), the `n^r` steps
`≤ (S+2)^(r+Cs) ≤ B(P)` (`rpvSteps_le`, `rpvN_le_size`, `rpvPoly_le_bound`), the
`hs` query `≤ B(P)` (`hCh` with `rpvFamily_card_le`, then `rpvHs_term_le` with
`n = G.n`, `L = (G.rpathFamily r).length` and `Graph.Proved.rpathFamily_length_le`,
after `mul_comm` if needed); the sum `≤ 4 B(P) ≤ B(P+2)` (`rpvFour_mul_bound_le`,
`positivity`). Rewrite with `rpvRpvc_time`, `push_cast`, `linarith`. -/
theorem rpvRpvc_time_le (M : Model RPVCOps ℕ) (r Ch Cs : ℕ)
    (hCh : ∀ (N : ℕ) (F : List (Finset (Fin N))) (k : ℕ), (∀ s ∈ F, s.card ≤ r) →
      (M.cost (RPVCOps.hs r N F k) : ℝ) ≤ ((N : ℝ) + F.length + 2) ^ Ch * 2 ^ (Ch * hsExp k))
    (hCs : ∀ G : Graph, (M.cost (RPVCOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cs)
    (G : Graph) (k : ℕ) :
    (((rpvc r G k).time M : ℕ) : ℝ) ≤
      2 ^ (((Ch * (r + 2) + r + Cs + 2 : ℕ) : ℝ) * hsExp k) *
        ((G.size : ℝ) + 2) ^ (Ch * (r + 2) + r + Cs + 2) := by
  have hn : G.n ≤ G.size := rpvN_le_size G
  have hP1 : Cs ≤ Ch * (r + 2) + r + Cs := by omega
  have hP2 : r + Cs ≤ Ch * (r + 2) + r + Cs := by omega
  have hP3 : Ch * (r + 2) ≤ Ch * (r + 2) + r + Cs := by omega
  have hc1 := hCs G
  have hc0 : (0 : ℝ) ≤ (M.cost (RPVCOps.step G) : ℝ) := Nat.cast_nonneg _
  have hsteps := rpvSteps_le (r := r) hn hc0 hc1
  have hpoly1 := rpvPoly_le_bound (e := Cs) (P := Ch * (r + 2) + r + Cs) hP1 G.size k
  have hpoly2 := rpvPoly_le_bound (e := r + Cs) (P := Ch * (r + 2) + r + Cs) hP2 G.size k
  have hL : (G.rpathFamily r).length ≤ G.n ^ r := Graph.Proved.rpathFamily_length_le G r
  have hhs : (M.cost (RPVCOps.hs r G.n (G.rpathFamily r) k) : ℝ) ≤
      (2 : ℝ) ^ (((Ch * (r + 2) + r + Cs : ℕ) : ℝ) * hsExp k) *
        ((G.size : ℝ) + 2) ^ (Ch * (r + 2) + r + Cs) :=
    le_trans (hCh G.n (G.rpathFamily r) k (rpvFamily_card_le G r)) (rpvHs_term_le hn hL hP3)
  have h4 := rpvFour_mul_bound_le (Ch * (r + 2) + r + Cs) G.size k
  have ht : (((rpvc r G k).time M : ℕ) : ℝ) =
      (M.cost (RPVCOps.step G) : ℝ) + (G.n : ℝ) ^ r * (M.cost (RPVCOps.step G) : ℝ) +
        (M.cost (RPVCOps.hs r G.n (G.rpathFamily r) k) : ℝ) := by
    simp only [rpvRpvc_time, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [ht]
  linarith

/-! ## A trivial admissible model -/

open Classical in
/-- The model answering `hs` by classical decision of `HSYes`, at cost 0. -/
noncomputable def rpvModel : Model RPVCOps ℕ where
  evalQuery := fun q => match q with
    | .hs _ N F k => decide (HSYes N F k)
    | .step _ => ()
  cost := fun _ => 0

/-- The `hs` answer of `rpvModel`: `simp [rpvModel]` (or `decide_eq_true_iff`). -/
theorem rpvModel_hs (d N : ℕ) (F : List (Finset (Fin N))) (k : ℕ) :
    rpvModel.evalQuery (RPVCOps.hs d N F k) = true ↔ HSYes N F k := by
  simp [rpvModel]

/-- `rpvModel` is admissible: `hs_correct` by `rpvModel_hs`; both cost fields with
`C = 0`, since every cost is `0` (`simp [rpvModel]`, `positivity`). -/
theorem rpvModel_admissible : RPVCAdmissible rpvModel := by
  refine ⟨fun d N F k _ => rpvModel_hs d N F k, fun d => ⟨0, fun N F k _ => ?_⟩, ⟨0, fun G => ?_⟩⟩
  · show ((0 : ℕ) : ℝ) ≤ _
    push_cast
    positivity
  · simp [rpvModel]

namespace Proved

theorem hsExp_eq_gWW (x : ℝ) : hsExp x = gWW x := by
  unfold hsExp satExp gWW
  ring

theorem rpvcAdmissible_exists : ∃ M : Model RPVCOps ℕ, RPVCAdmissible M := by
  exact ⟨rpvModel, rpvModel_admissible⟩

theorem rpvc_correct_and_time (M : Model RPVCOps ℕ) (hM : RPVCAdmissible M) (r : ℕ) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      ((rpvc r G k).eval M = true ↔ G.RPVCYes r k) ∧
      (((rpvc r G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * hsExp k) * ((G.size : ℝ) + 2) ^ C := by
  obtain ⟨Ch, hCh⟩ := hM.hs_cost r
  obtain ⟨Cs, hCs⟩ := hM.step_cost
  exact ⟨Ch * (r + 2) + r + Cs + 2, fun G k =>
    ⟨rpvRpvc_correct M hM r G k, rpvRpvc_time_le M r Ch Cs hCh hCs G k⟩⟩

end Proved

end SubexpDeletion
