module

public import SubexpDeletion.Cost

@[expose] public section

/-!
# Assembly of `thm:fvs` (`fvs_correct_and_time`) from the helper lemmas

Correctness: loop vertices are forced (`card_loopVerts_le_of_isFVS`),
`upTo` is correct on the simple graph `(subdivide G)[univ \ D₀]`
(`upTo_correct`, `subdivide_simpleOn`), and solutions correspond
(`exists_subdivide_fvs`, `project_isFVS`, `card_project_le`).
Cost: `fvs_time_le` and `final_cost_bound`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion.Proved

theorem fvs_correct_and_time (M : Model FVSOps ℕ) (hM : Admissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (match (FVSAlg.fvs G k).eval M with
        | none => ¬ ∃ S : Finset (Fin G.n), S.card ≤ k ∧ G.IsFVS S
        | some S => S.card ≤ k ∧ G.IsFVS S) ∧
      (((FVSAlg.fvs G k).time M : ℕ) : ℝ) ≤
        2 ^ k * 2 ^ (C * gWW k) * ((G.size : ℝ) + 2) ^ C := by
  obtain ⟨Cw, hw⟩ := hM.ww_cost
  obtain ⟨Cc, hc⟩ := hM.ccl_cost
  obtain ⟨Cs, hs⟩ := hM.step_cost
  have hcc : CostConsts M Cw Cc Cs := ⟨hw, hc, hs⟩
  obtain ⟨C, hC⟩ := final_cost_bound Cw Cc Cs
  refine ⟨C, fun G k => ⟨?_, ?_⟩⟩
  · have hU := upTo_correct M hM (subdivide_simpleOn G)
      (k - (FVSAlg.loopVerts G).card) (FVSAlg.subdivide G).n
    unfold FVSAlg.fvs
    simp only [Prog.eval_bind]
    split_ifs with hk
    · rintro ⟨S, hSk, hS⟩
      have := card_loopVerts_le_of_isFVS G hS
      omega
    · simp only [Prog.eval_bind]
      rcases hr : (FVSAlg.upTo (FVSAlg.subdivide G) (univ \ FVSAlg.loopVerts G)
          (k - (FVSAlg.loopVerts G).card) (FVSAlg.subdivide G).n).eval M with _ | T
      · rw [hr] at hU
        simp only [Prog.eval_pure]
        rintro ⟨S, hSk, hS⟩
        obtain ⟨T, hTk, hT⟩ := exists_subdivide_fvs G hS hSk
        refine hU ⟨T, hTk, ?_⟩
        refine (congrArg (fun U => (FVSAlg.subdivide G).IsFVSOn U T) ?_).mpr hT
        exact Finset.filter_true_of_mem fun v _ => v.isLt
      · rw [hr] at hU
        obtain ⟨hTk, hT⟩ := hU
        simp only [Prog.eval_pure]
        have hT' : (FVSAlg.subdivide G).IsFVSOn (univ \ FVSAlg.loopVerts G) T := by
          refine (congrArg (fun U => (FVSAlg.subdivide G).IsFVSOn U T) ?_).mp hT
          exact Finset.filter_true_of_mem fun v _ => v.isLt
        refine ⟨?_, project_isFVS G hT'⟩
        calc (FVSAlg.project G (T ∪ FVSAlg.loopVerts G)).card
            ≤ (T ∪ FVSAlg.loopVerts G).card := card_project_le G _
          _ ≤ T.card + (FVSAlg.loopVerts G).card := Finset.card_union_le _ _
          _ ≤ k := by omega
  · refine (fvs_time_le M hM hcc G k).trans ?_
    exact hC G.size (FVSAlg.subdivide G).size (FVSAlg.subdivide G).n k _
      (subdivide_size_le G) (subdivide_n_le G) (Nat.sub_le _ _)

end SubexpDeletion.Proved

#print axioms SubexpDeletion.Proved.fvs_correct_and_time
