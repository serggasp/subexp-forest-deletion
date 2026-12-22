module

public import SubexpDeletion.PVC

@[expose] public section

/-!
# Proofs of the encoding of `thm:pvc` (`pvcCNF_wellformed`, `pvcCNF_count`)

`pvcCNF G` is a 3-CNF on the variables `< G.n` with at most `n^3` clauses,
satisfied by `α` iff `{v | α v}` is a 3-path cover (`pvcPaths_sat_iff`).
Assignments `Fin n → Bool` correspond to vertex sets, and `Σ_v x_v` is the
size of the set (`linVal_sizeForm`), so `N_j` counts the covers of size `j`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-- The vertex set selected by an assignment. -/
def selOf (G : Graph) (α : ℕ → Bool) : Finset (Fin G.n) := univ.filter (fun v => α v.val = true)

-- proof of `pvcPaths_width3` by claude-haiku (fallback, compile round 1)
/-- Path clauses have 3 literals: `List.mem_map`. -/
theorem pvcPaths_width3 (G : Graph) : CNF.Width3 (pvcCNF G) := by
  unfold CNF.Width3
  intro c hc
  unfold pvcCNF at hc
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hc
  simp

-- proof of `pvcPaths_varsLt` by claude-haiku (fallback, compile round 1)
/-- Path clauses use the vertex variables: `List.mem_map`, `Fin.isLt`. -/
theorem pvcPaths_varsLt (G : Graph) : CNF.VarsLt G.n (pvcCNF G) := by
  unfold CNF.VarsLt
  intro c hc
  unfold pvcCNF at hc
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hc
  intro l hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact t.1.isLt
  · exact t.2.1.isLt
  · exact t.2.2.isLt

-- proof of `pvcPaths_length_le` by claude-haiku (fallback, compile round 2)
/-- At most `n^3` path clauses: `List.length_map`, `Finset.length_toList`,
`Finset.card_filter_le`, `Finset.card_univ`, `Fintype.card_prod`,
`Fintype.card_fin`. -/
theorem pvcPaths_length_le (G : Graph) : (pvcCNF G).length ≤ G.n ^ 3 := by
  classical
  unfold pvcCNF
  rw [List.length_map, Finset.length_toList]
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] <;> ring

-- proof of `pvcPaths_sat_iff` by claude-haiku (fallback, compile round 1)
open Classical in
/-- The path clauses hold iff the selected set is a 3-path cover: a clause
`[u, v, w]` is satisfied iff one of `α u, α v, α w` is true; membership in
the filter is exactly the path condition (`Finset.mem_toList`,
`Finset.mem_filter`, `selOf`). -/
theorem pvcPaths_sat_iff (G : Graph) (α : ℕ → Bool) :
    CNF.Sat α (pvcCNF G) ↔ G.IsP3Cover (selOf G α) := by
  constructor
  · intro hS u v w huv hvw huw
    have hmem : ([⟨u.val, true⟩, ⟨v.val, true⟩, ⟨w.val, true⟩] : Clause) ∈ pvcCNF G := by
      unfold pvcCNF
      exact List.mem_map.2 ⟨(u, v, w), by simp [huv, hvw, huw], rfl⟩
    obtain ⟨l, hl, hlv⟩ := hS _ hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · left
      simpa [selOf, Lit.eval] using hlv
    · right; left
      simpa [selOf, Lit.eval] using hlv
    · right; right
      simpa [selOf, Lit.eval] using hlv
  · intro hC c hc
    unfold pvcCNF at hc
    obtain ⟨⟨u, v, w⟩, ht, rfl⟩ := List.mem_map.1 hc
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    rcases hC u v w h1 h2 h3 with h | h | h
    · exact ⟨⟨u.val, true⟩, by simp, by simpa [selOf, Lit.eval] using h⟩
    · exact ⟨⟨v.val, true⟩, by simp, by simpa [selOf, Lit.eval] using h⟩
    · exact ⟨⟨w.val, true⟩, by simp, by simpa [selOf, Lit.eval] using h⟩

/-- `Σ_v x_v` is the number of true variables. -/
theorem linVal_sizeForm (n : ℕ) (α : Fin n → Bool) :
    linVal n (sizeForm n) α = (univ.filter (fun v => α v = true)).card := by
  unfold linVal sizeForm
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [List.getD_eq_getElem _ _ (by simp)]
  cases α i <;> simp

/-- `selOf` of an extended assignment is the set of true variables. -/
theorem selOf_extend (G : Graph) (α : Fin G.n → Bool) :
    selOf G (CNF.extend α) = univ.filter (fun v => α v = true) := by
  ext v
  simp [selOf, CNF.extend]

namespace Proved

theorem pvcCNF_wellformed (G : Graph) :
    (pvcCNF G).Width3 ∧ (pvcCNF G).VarsLt G.n ∧ (pvcCNF G).length ≤ G.n ^ 3 :=
  ⟨pvcPaths_width3 G, pvcPaths_varsLt G, pvcPaths_length_le G⟩

open Classical in
theorem pvcCNF_count (G : Graph) (j : ℕ) :
    numV G.n ⟨pvcCNF G, []⟩ [sizeForm G.n] [j] =
      ((univ : Finset (Finset (Fin G.n))).filter (fun S => S.card = j ∧ G.IsP3Cover S)).card := by
  unfold numV
  refine Finset.card_nbij' (fun α => univ.filter (fun v => α v = true))
    (fun S v => decide (v ∈ S)) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα ⊢
    obtain ⟨⟨hc, -⟩, hv⟩ := hα
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
    refine ⟨by rw [← linVal_sizeForm]; exact hv, ?_⟩
    rw [← selOf_extend]
    exact (pvcPaths_sat_iff G _).1 hc
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
    obtain ⟨hcard, hcov⟩ := hS
    have hset : (univ.filter (fun v => decide (v ∈ S) = true)) = S := by ext v; simp
    refine ⟨⟨?_, by simp⟩, ?_⟩
    · show CNF.Sat _ _
      rw [pvcPaths_sat_iff, selOf_extend, hset]; exact hcov
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rw [linVal_sizeForm, hset, hcard]
  · intro α _
    funext v; simp
  · intro S _
    ext v; simp

end Proved

end SubexpDeletion
