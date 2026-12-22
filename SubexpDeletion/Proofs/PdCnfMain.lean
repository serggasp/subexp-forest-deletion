module

public import SubexpDeletion.PdCNF
public import SubexpDeletion.CnfBasic
public import SubexpDeletion.Proofs.Orientation

@[expose] public section

/-!
# Proofs of `lem:pd-cnf` (`pdGamma_size`, `pdGamma_correct`)

Plan. Write `p = Quot.out (J.ends e) = (a, b)`.

* The pieces of `pdGamma` as definitions (`pdEdgeClauses`, `pdEdgeCl`,
  `pdEdgeOut`, `pdQCl`, `pdLists`) with `rfl` unfolding lemmas.
* Edge clauses: variables below `n + 3m`, at most six literals per edge.
* Out-literals: variables below `n + 3m`; at most two per edge in total, so
  `Σ_v |outLits v| ≤ 2m`.
* Q clauses: width `|q| ≤ 2`, variables below `n`, satisfied iff every `q`
  contains a true `d_v`.
* Soundness: orient edge `e` out of `a` if `t_{e,a}` is true, else out of
  `b` (`pdOutEnd`); each edge of `J - S` oriented out of `v` makes an
  out-literal of `v` true, so `lem:orientation` applies.
* Completeness: from an orientation `o`, the assignment `pdAssign J S o`
  sets `d_v = [v ∈ S]`, and for an edge of `J - S` sets `z_e = 1`,
  `t_{e,a} = [o e = a]`, `t_{e,b} = [o e ≠ a]` (all zero for the other
  edges); the out-literals of `v` that are true are then at most the edges
  of `J - S` oriented out of `v`.

(Most lemmas are those of the earlier 3-CNF version, whose at-most-one
chains and counter are gone.)
-/

open Finset

namespace SubexpDeletion

/-! ## The pieces of the formula -/

open Classical in
/-- The two clauses of edge `e` (none for a loop). -/
noncomputable def pdEdgeClauses (J : Graph) (e : Fin J.m) : CNF :=
  let p := Quot.out (J.ends e)
  if p.1 = p.2 then []
  else [[J.dLit p.1, J.dLit p.2, J.zLit e], [(J.zLit e).neg, J.tALit e, J.tBLit e]]

/-- All edge clauses. -/
noncomputable def pdEdgeCl (J : Graph) : CNF := (List.finRange J.m).flatMap (pdEdgeClauses J)

open Classical in
/-- The out-literals of `v` contributed by edge `e`. -/
noncomputable def pdEdgeOut (J : Graph) (v : Fin J.n) (e : Fin J.m) : List Lit :=
  let p := Quot.out (J.ends e)
  if p.1 = p.2 then (if p.1 = v then [(J.dLit v).neg] else [])
  else (if p.1 = v then [J.tALit e] else []) ++ (if p.2 = v then [J.tBLit e] else [])

/-- The clauses of `Q`. -/
noncomputable def pdQCl (J : Graph) (Q : List (Finset (Fin J.n))) : CNF :=
  Q.map (fun q => q.toList.map J.dLit)

/-- The lists of out-literals, vertex by vertex. -/
noncomputable def pdLists (J : Graph) : List (List Lit) := (List.finRange J.n).map J.outLits

/-- `pdGamma` in terms of its pieces (`rfl`). -/
theorem pdGamma_eq (J : Graph) (Q : List (Finset (Fin J.n))) :
    pdGamma J Q = ⟨pdEdgeCl J ++ pdQCl J Q, pdLists J⟩ := rfl

/-- `outLits` in terms of `pdEdgeOut` (`rfl`). -/
theorem pdOutLits_eq (J : Graph) (v : Fin J.n) :
    J.outLits v = (List.finRange J.m).flatMap (pdEdgeOut J v) := rfl

/-! ## Generic list facts -/

-- proof of `pdSat_flatMap` by claude-haiku (fallback, compile round 1)
/-- `Sat` of a `flatMap`: `CNF.Sat`, `List.mem_flatMap`; both directions by
unfolding. -/
theorem pdSat_flatMap {ι : Type*} (β : ℕ → Bool) (l : List ι) (f : ι → CNF) :
    CNF.Sat β (l.flatMap f) ↔ ∀ i ∈ l, (f i).Sat β := by
  constructor
  · intro h i hi c hc
    exact h c (List.mem_flatMap.mpr ⟨i, hi, hc⟩)
  · intro h c hc
    obtain ⟨i, hi, hc'⟩ := List.mem_flatMap.mp hc
    exact h i hi c hc'

-- proof of `pdWidth3_flatMap` by claude-haiku (fallback, compile round 2)
/-- `Width3` of a `flatMap`: `CNF.Width3`, `List.mem_flatMap`. -/
theorem pdWidth3_flatMap {ι : Type*} (l : List ι) (f : ι → CNF)
    (h : ∀ i ∈ l, (f i).Width3) : CNF.Width3 (l.flatMap f) := by
  intro c hc
  obtain ⟨i, hi, hc'⟩ := List.mem_flatMap.mp hc
  exact h i hi c hc'

-- proof of `pdVarsLt_flatMap` by claude-haiku (fallback, compile round 2)
/-- `VarsLt` of a `flatMap`: `CNF.VarsLt`, `List.mem_flatMap`. -/
theorem pdVarsLt_flatMap {ι : Type*} (N : ℕ) (l : List ι) (f : ι → CNF)
    (h : ∀ i ∈ l, (f i).VarsLt N) : CNF.VarsLt N (l.flatMap f) := by
  intro c hc
  obtain ⟨i, hi, hc'⟩ := List.mem_flatMap.mp hc
  exact h i hi c hc'

-- proof of `pdLength_flatMap_finRange` by claude-haiku (fallback, compile round 1)
/-- Length of a `flatMap` over `finRange` as a `Finset` sum:
`List.length_flatMap`, then `Fin.sum_univ_def` (read backwards). -/
theorem pdLength_flatMap_finRange {α : Type*} (m : ℕ) (f : Fin m → List α) :
    ((List.finRange m).flatMap f).length = ∑ e, (f e).length := by
  rw [List.length_flatMap, Fin.sum_univ_def]

-- proof of `pdCountP_flatMap_finRange` by claude-haiku (fallback, compile round 3)
/-- `countP` of a `flatMap` over `finRange` as a `Finset` sum:
`List.countP_flatMap`, then `Fin.sum_univ_def` (read backwards). -/
theorem pdCountP_flatMap_finRange {α : Type*} (m : ℕ) (f : Fin m → List α) (q : α → Bool) :
    ((List.finRange m).flatMap f).countP q = ∑ e, (f e).countP q := by
  rw [List.countP_flatMap, Fin.sum_univ_def]
  rfl

-- proof of `pdCard_le_sum` by claude-haiku (fallback, compile round 2)
/-- A set of edges each with weight at least one has at most the total
weight: `Finset.card_eq_sum_ones`, `Finset.sum_le_sum` on `s`, then
`Finset.sum_le_sum_of_subset` (`s ⊆ univ`, weights are natural numbers). -/
theorem pdCard_le_sum {m : ℕ} (s : Finset (Fin m)) (g : Fin m → ℕ) (h : ∀ e ∈ s, 1 ≤ g e) :
    s.card ≤ ∑ e, g e := by
  have h1 : s.card = ∑ _e ∈ s, 1 := by simp
  rw [h1]
  exact (Finset.sum_le_sum h).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

-- proof of `pdSum_le_card` by claude-haiku (fallback, compile round 2)
/-- Weights bounded by the indicator of `s` sum to at most `|s|`:
`Finset.sum_le_sum` with `h`, then `Finset.sum_boole` (or
`Finset.sum_ite_mem`, `Finset.card_eq_sum_ones`) and `Finset.univ_inter`. -/
theorem pdSum_le_card {m : ℕ} (s : Finset (Fin m)) (g : Fin m → ℕ)
    (h : ∀ e, g e ≤ if e ∈ s then 1 else 0) : ∑ e, g e ≤ s.card := by
  exact (Finset.sum_le_sum (fun e _ => h e)).trans (le_of_eq (by simp [Finset.sum_boole]))

/-! ## Ends of an edge -/

-- proof of `pdEnds_eq` by claude-haiku (fallback, compile round 3)
/-- The ends of `e` are the two components of `Quot.out`:
`Quot.out_eq` (a `Sym2` is a quotient of pairs). -/
theorem pdEnds_eq (J : Graph) (e : Fin J.m) :
    J.ends e = s((Quot.out (J.ends e)).1, (Quot.out (J.ends e)).2) := by
  conv_lhs => rw [← Quot.out_eq (J.ends e)]

-- proof of `pdMem_edgesIn_iff` by claude-haiku (fallback, compile round 1)
/-- An edge lies in `J - S` iff both its ends avoid `S`.
Proof: unfold `MGraph.edgesIn` (`Finset.mem_filter`, `Graph.toM`), rewrite
with `pdEnds_eq`, `Sym2.mem_iff`, `Finset.mem_sdiff`, `Finset.mem_univ`;
`constructor` and `simp`/`tauto`. -/
theorem pdMem_edgesIn_iff (J : Graph) (S : Finset (Fin J.n)) (e : Fin J.m) :
    e ∈ J.toM.edgesIn (univ \ S) ↔
      (Quot.out (J.ends e)).1 ∉ S ∧ (Quot.out (J.ends e)).2 ∉ S := by
  have key : ∀ v, v ∈ J.ends e ↔
      (v = (Quot.out (J.ends e)).1 ∨ v = (Quot.out (J.ends e)).2) := by
    intro v
    conv_lhs => rw [pdEnds_eq J e]
    exact Sym2.mem_iff
  simp only [MGraph.edgesIn, Graph.toM, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, and_true]
  constructor
  · intro h
    exact ⟨fun hS => h _ ((key _).mpr (Or.inl rfl)) hS, fun hS => h _ ((key _).mpr (Or.inr rfl)) hS⟩
  · rintro ⟨h1, h2⟩ v hv hS
    rcases (key v).mp hv with rfl | rfl
    · exact h1 hS
    · exact h2 hS

/-! ## Variables of the named literals -/

-- proof of `pdDLit_var_lt` by claude-haiku (fallback, compile round 1)
/-- `d_v` is variable `v < n`: `Graph.dLit`, `v.isLt`. -/
theorem pdDLit_var_lt (J : Graph) (v : Fin J.n) : (J.dLit v).var < J.n := by
  show v.val < J.n
  exact v.isLt

-- proof of `pdTALit_var_lt` by claude-haiku (fallback, compile round 2)
/-- `t_{e,a} = n + 3e < n + 3m`: `Graph.tALit`, `e.isLt`, `omega`. -/
theorem pdTALit_var_lt (J : Graph) (e : Fin J.m) : (J.tALit e).var < J.n + 3 * J.m := by
  show J.n + 3 * e.val < J.n + 3 * J.m
  have := e.isLt
  omega

-- proof of `pdTBLit_var_lt` by claude-haiku (fallback, compile round 1)
/-- `t_{e,b} = n + 3e + 1 < n + 3m`: `Graph.tBLit`, `e.isLt`, `omega`. -/
theorem pdTBLit_var_lt (J : Graph) (e : Fin J.m) : (J.tBLit e).var < J.n + 3 * J.m := by
  unfold Graph.tBLit
  have := e.isLt
  simp only
  omega

-- proof of `pdZLit_var_lt` by claude-haiku (fallback, compile round 1)
/-- `z_e = n + 3e + 2 < n + 3m`: `Graph.zLit`, `e.isLt`, `omega`. -/
theorem pdZLit_var_lt (J : Graph) (e : Fin J.m) : (J.zLit e).var < J.n + 3 * J.m := by
  unfold Graph.zLit
  have := e.isLt
  simp only
  omega

/-- Negation keeps the variable: `rfl`. -/
theorem pdNeg_var (l : Lit) : l.neg.var = l.var := rfl

/-! ## Edge clauses -/

-- proof of `pdEdgeClauses_loop` by claude-haiku (fallback, compile round 1)
/-- A loop has no edge clause: unfold `pdEdgeClauses`, `if_pos`. -/
theorem pdEdgeClauses_loop (J : Graph) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2) : pdEdgeClauses J e = [] := by
  unfold pdEdgeClauses
  rw [if_pos h]

-- proof of `pdEdgeClauses_nonloop` by claude-haiku (fallback, compile round 1)
/-- A non-loop has its two clauses: unfold `pdEdgeClauses`, `if_neg`. -/
theorem pdEdgeClauses_nonloop (J : Graph) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 ≠ (Quot.out (J.ends e)).2) :
    pdEdgeClauses J e =
      [[J.dLit (Quot.out (J.ends e)).1, J.dLit (Quot.out (J.ends e)).2, J.zLit e],
        [(J.zLit e).neg, J.tALit e, J.tBLit e]] := by
  unfold pdEdgeClauses
  rw [if_neg h]

-- proof of `pdEdgeClauses_width3` by claude-haiku (fallback, compile round 2)
/-- Width: `by_cases` loop, `pdEdgeClauses_loop`/`_nonloop`,
`simp [CNF.Width3]`. -/
theorem pdEdgeClauses_width3 (J : Graph) (e : Fin J.m) : (pdEdgeClauses J e).Width3 := by
  by_cases h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
  · rw [pdEdgeClauses_loop J e h]
    simp [CNF.Width3]
  · rw [pdEdgeClauses_nonloop J e h]
    simp [CNF.Width3]

-- proof of `pdEdgeClauses_varsLt` by claude-haiku (fallback, compile round 2)
/-- Variables below `n + 3m`: `by_cases` loop; for a non-loop every literal
is a `d` (`pdDLit_var_lt`, `n ≤ n + 3m`), `z`, `¬z` (`pdNeg_var`), `t_a`
or `t_b` (`pdZLit_var_lt`, ...); `simp [CNF.VarsLt]` then `omega`. -/
theorem pdEdgeClauses_varsLt (J : Graph) (e : Fin J.m) :
    (pdEdgeClauses J e).VarsLt (J.n + 3 * J.m) := by
  unfold CNF.VarsLt
  by_cases h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
  · rw [pdEdgeClauses_loop J e h]
    intro c hc
    simp at hc
  · rw [pdEdgeClauses_nonloop J e h]
    intro c hc l hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · have := pdDLit_var_lt J (Quot.out (J.ends e)).1
        omega
      · have := pdDLit_var_lt J (Quot.out (J.ends e)).2
        omega
      · exact pdZLit_var_lt J e
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [pdNeg_var]
        exact pdZLit_var_lt J e
      · exact pdTALit_var_lt J e
      · exact pdTBLit_var_lt J e

-- proof of `pdEdgeClauses_length_le` by claude-haiku (fallback, compile round 2)
/-- At most two clauses per edge: `by_cases` loop, `simp`. -/
theorem pdEdgeClauses_length_le (J : Graph) (e : Fin J.m) :
    (pdEdgeClauses J e).length ≤ 2 := by
  by_cases h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
  · rw [pdEdgeClauses_loop J e h]
    simp
  · rw [pdEdgeClauses_nonloop J e h]
    simp

-- proof of `pdEdgeCl_width3` by claude-haiku (fallback, compile round 2)
/-- `pdWidth3_flatMap` with `pdEdgeClauses_width3`. -/
theorem pdEdgeCl_width3 (J : Graph) : (pdEdgeCl J).Width3 := by
  unfold pdEdgeCl
  exact pdWidth3_flatMap _ _ (fun e _ => pdEdgeClauses_width3 J e)

-- proof of `pdEdgeCl_varsLt` by claude-haiku (fallback, compile round 2)
/-- `pdVarsLt_flatMap` with `pdEdgeClauses_varsLt`. -/
theorem pdEdgeCl_varsLt (J : Graph) : (pdEdgeCl J).VarsLt (J.n + 3 * J.m) := by
  unfold pdEdgeCl
  exact pdVarsLt_flatMap _ _ _ (fun e _ => pdEdgeClauses_varsLt J e)

-- proof of `pdEdgeCl_length_le` by claude-haiku (fallback, compile round 2)
/-- `pdLength_flatMap_finRange`, `Finset.sum_le_sum` with
`pdEdgeClauses_length_le`, `Finset.sum_const`, `Finset.card_univ`,
`Fintype.card_fin`, `smul_eq_mul`. -/
theorem pdEdgeCl_length_le (J : Graph) : (pdEdgeCl J).length ≤ 2 * J.m := by
  unfold pdEdgeCl
  rw [pdLength_flatMap_finRange]
  calc ∑ e, (pdEdgeClauses J e).length ≤ ∑ _e : Fin J.m, 2 :=
        Finset.sum_le_sum (fun e _ => pdEdgeClauses_length_le J e)
    _ = 2 * J.m := by simp [mul_comm]

/-! ## Out-literals -/

-- proof of `pdEdgeOut_loop` by claude-haiku (fallback, compile round 2)
/-- Out-literals of a loop: unfold `pdEdgeOut`, `if_pos`. -/
theorem pdEdgeOut_loop (J : Graph) (v : Fin J.n) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2) :
    pdEdgeOut J v e = if (Quot.out (J.ends e)).1 = v then [(J.dLit v).neg] else [] := by
  unfold pdEdgeOut
  rw [if_pos h]

-- proof of `pdEdgeOut_nonloop` by claude-haiku (fallback, compile round 2)
/-- Out-literals of a non-loop: unfold `pdEdgeOut`, `if_neg`. -/
theorem pdEdgeOut_nonloop (J : Graph) (v : Fin J.n) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 ≠ (Quot.out (J.ends e)).2) :
    pdEdgeOut J v e =
      (if (Quot.out (J.ends e)).1 = v then [J.tALit e] else []) ++
        (if (Quot.out (J.ends e)).2 = v then [J.tBLit e] else []) := by
  unfold pdEdgeOut
  rw [if_neg h]

-- proof of `pdEdgeOut_vars` by claude-haiku (fallback, compile round 2)
/-- Variables of the out-literals of an edge: `by_cases` loop,
`pdEdgeOut_loop`/`_nonloop`, `split_ifs`, `simp`; `¬d_v` has variable
`v < n ≤ n + 3m` (`pdNeg_var`, `pdDLit_var_lt`), `t_a`, `t_b` by
`pdTALit_var_lt`, `pdTBLit_var_lt`. -/
theorem pdEdgeOut_vars (J : Graph) (v : Fin J.n) (e : Fin J.m) :
    ∀ x ∈ pdEdgeOut J v e, x.var < J.n + 3 * J.m := by
  intro x hx
  unfold pdEdgeOut at hx
  by_cases h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
  · rw [if_pos h] at hx
    split_ifs at hx with hv
    · simp only [List.mem_singleton] at hx
      subst hx
      rw [pdNeg_var]
      have := pdDLit_var_lt J v
      omega
    · simp at hx
  · rw [if_neg h] at hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · split_ifs at hx with hv
      · simp only [List.mem_singleton] at hx
        subst hx
        exact pdTALit_var_lt J e
      · simp at hx
    · split_ifs at hx with hv
      · simp only [List.mem_singleton] at hx
        subst hx
        exact pdTBLit_var_lt J e
      · simp at hx

-- proof of `pdLists_mem` by claude-haiku (fallback, compile round 2)
/-- Membership in `pdLists`: `List.mem_map`, `List.mem_finRange`. -/
theorem pdLists_mem (J : Graph) (l : List Lit) :
    l ∈ pdLists J ↔ ∃ v : Fin J.n, J.outLits v = l := by
  unfold pdLists
  simp only [List.mem_map, List.mem_finRange, true_and]

-- proof of `pdOutLits_mem_lists` by claude-haiku (fallback, compile round 4)
/-- Every vertex has its list: `pdLists_mem`. -/
theorem pdOutLits_mem_lists (J : Graph) (v : Fin J.n) : J.outLits v ∈ pdLists J := by
  exact (pdLists_mem J _).2 ⟨v, rfl⟩

-- proof of `pdLists_vars` by claude-haiku (fallback, compile round 2)
/-- All literals of the chains are below `n + 3m`: `pdLists_mem`,
`pdOutLits_eq`, `List.mem_flatMap`, `pdEdgeOut_vars`. -/
theorem pdLists_vars (J : Graph) : ∀ l ∈ pdLists J, ∀ x ∈ l, x.var < J.n + 3 * J.m := by
  intro l hl x hx
  obtain ⟨v, rfl⟩ := (pdLists_mem J l).1 hl
  rw [pdOutLits_eq] at hx
  obtain ⟨e, _, hx⟩ := List.mem_flatMap.1 hx
  exact pdEdgeOut_vars J v e x hx

-- proof of `pdEdgeOut_length_sum` by claude-haiku (fallback, compile round 2)
/-- An edge gives at most two out-literals in total.
Proof: `by_cases` loop. Loop: `pdEdgeOut_loop`, the sum is
`∑ v, if a = v then 1 else 0 = 1` (`apply_ite List.length`,
`Finset.sum_ite_eq`). Non-loop: `pdEdgeOut_nonloop`, `List.length_append`,
`Finset.sum_add_distrib`, two such sums, each 1. -/
theorem pdEdgeOut_length_sum (J : Graph) (e : Fin J.m) :
    ∑ v, (pdEdgeOut J v e).length ≤ 2 := by
  by_cases h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
  · have key : ∀ v, (pdEdgeOut J v e).length =
        if (Quot.out (J.ends e)).1 = v then 1 else 0 := by
      intro v
      rw [pdEdgeOut_loop J v e h]
      split_ifs <;> simp
    simp [key]
  · have key : ∀ v, (pdEdgeOut J v e).length =
        (if (Quot.out (J.ends e)).1 = v then 1 else 0) +
          (if (Quot.out (J.ends e)).2 = v then 1 else 0) := by
      intro v
      rw [pdEdgeOut_nonloop J v e h]
      split_ifs <;> simp
    simp [key, Finset.sum_add_distrib]

-- proof of `pdOutLits_length` by claude-haiku (fallback, compile round 2)
/-- `|outLits v| = Σ_e |pdEdgeOut v e|`: `pdOutLits_eq`,
`pdLength_flatMap_finRange`. -/
theorem pdOutLits_length (J : Graph) (v : Fin J.n) :
    (J.outLits v).length = ∑ e, (pdEdgeOut J v e).length := by
  rw [pdOutLits_eq, pdLength_flatMap_finRange]

-- proof of `pdLists_length_sum` by claude-haiku (fallback, compile round 1)
/-- `Σ_v |outLits v| ≤ 2m`.
Proof: `pdLists`, `List.map_map`, `← Fin.sum_univ_def`, `pdOutLits_length`,
`Finset.sum_comm`, then `Finset.sum_le_sum` with `pdEdgeOut_length_sum` and
`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`. -/
theorem pdLists_length_sum (J : Graph) : ((pdLists J).map List.length).sum ≤ 2 * J.m := by
  have h1 : ((pdLists J).map List.length).sum = ∑ v : Fin J.n, (J.outLits v).length := by
    rw [Fin.sum_univ_def, pdLists, List.map_map]
    rfl
  rw [h1]
  simp_rw [pdOutLits_length]
  rw [Finset.sum_comm]
  calc ∑ e : Fin J.m, ∑ v : Fin J.n, (pdEdgeOut J v e).length
      ≤ ∑ e : Fin J.m, (2 : ℕ) :=
        Finset.sum_le_sum fun e _ => pdEdgeOut_length_sum J e
    _ = 2 * J.m := by simp [mul_comm]

/-! ## Q clauses and the counter inputs -/

-- proof of `pdQCl_width3` by claude-haiku (fallback, compile round 1)
/-- Width `|q| ≤ 2`: `pdQCl`, `List.mem_map`, `List.length_map`,
`Finset.length_toList`, `hQ`, `omega`. -/
theorem pdQCl_width3 (J : Graph) (Q : List (Finset (Fin J.n))) (hQ : ∀ q ∈ Q, q.card ≤ 2) :
    (pdQCl J Q).Width3 := by
  unfold CNF.Width3 pdQCl
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  have := hQ q hq
  simp only [List.length_map, Finset.length_toList]
  omega

-- proof of `pdQCl_varsLt` by claude-haiku (fallback, compile round 1)
/-- Variables are `d`-variables: `pdQCl`, `List.mem_map`, `pdDLit_var_lt`. -/
theorem pdQCl_varsLt (J : Graph) (Q : List (Finset (Fin J.n))) : (pdQCl J Q).VarsLt J.n := by
  unfold CNF.VarsLt pdQCl
  intro c hc l hl
  rw [List.mem_map] at hc
  obtain ⟨q, _, rfl⟩ := hc
  rw [List.mem_map] at hl
  obtain ⟨v, _, rfl⟩ := hl
  exact pdDLit_var_lt J v

-- proof of `pdQCl_length` by claude-haiku (fallback, compile round 1)
/-- One clause per set: `pdQCl`, `List.length_map`. -/
theorem pdQCl_length (J : Graph) (Q : List (Finset (Fin J.n))) :
    (pdQCl J Q).length = Q.length := by
  unfold pdQCl
  simp only [List.length_map]

-- proof of `pdQCl_sat_iff` by claude-haiku (fallback, compile round 1)
/-- The `Q` clauses hold iff every `q ∈ Q` has a `v` with `d_v` true.
Proof: `CNF.Sat`, `pdQCl`, `List.forall_mem_map`, `List.exists_mem_map`
(or `List.mem_map`), `Finset.mem_toList`, and
`(J.dLit v).eval β = β v.val` (`Graph.dLit`, `Lit.eval`, `if_pos rfl`). -/
theorem pdQCl_sat_iff (J : Graph) (Q : List (Finset (Fin J.n))) (β : ℕ → Bool) :
    (pdQCl J Q).Sat β ↔ ∀ q ∈ Q, ∃ v ∈ q, β v.val = true := by
  unfold CNF.Sat pdQCl
  constructor
  · intro h q hq
    obtain ⟨l, hl, hev⟩ := h _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [List.mem_map] at hl
    obtain ⟨v, hv, rfl⟩ := hl
    refine ⟨v, Finset.mem_toList.mp hv, ?_⟩
    simpa [Graph.dLit, Lit.eval] using hev
  · intro h c hc
    rw [List.mem_map] at hc
    obtain ⟨q, hq, rfl⟩ := hc
    obtain ⟨v, hv, hb⟩ := h q hq
    exact ⟨Graph.dLit J v, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩,
      by simpa [Graph.dLit, Lit.eval] using hb⟩

-- proof of `pdDLits_vars` by claude-haiku (fallback, compile round 1)
/-- The counter inputs are below `n`: `List.mem_map`, `pdDLit_var_lt`. -/
theorem pdDLits_vars (J : Graph) : ∀ y ∈ (List.finRange J.n).map J.dLit, y.var < J.n := by
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨v, _, rfl⟩ := hy
  exact pdDLit_var_lt J v

-- proof of `pdDLits_length` by claude-haiku (fallback, compile round 1)
/-- `simp` (`List.length_map`, `List.length_finRange`). -/
theorem pdDLits_length (J : Graph) : ((List.finRange J.n).map J.dLit).length = J.n := by
  simp

-- proof of `pdDLits_countP` by claude-haiku (fallback, compile round 1)
/-- Under an assignment with `d_v = [v ∈ S]`, the number of true counter
inputs is `|S|`.
Proof: `List.countP_map`; the predicate is `fun v => decide (v ∈ S)` by
`hα` (`Graph.dLit`, `Lit.eval`); then
`List.countP_eq_length_filter`, and `S = univ.filter (· ∈ S)`, whose card is
the length of `(List.finRange J.n).filter` (e.g. via `Finset.card_filter`,
`Fin.sum_univ_def`, `List.countP_eq_sum` / induction-free `simp` lemmas such
as `List.countP_finRange`-style facts; alternatively prove
`((List.finRange n).countP p) = (univ.filter p).card` by
`Finset.card_def`, `Finset.filter_val`, `Fin.univ_val_map`,
`Multiset.countP_eq_card_filter`). -/
theorem pdDLits_countP (J : Graph) (S : Finset (Fin J.n)) {α : ℕ → Bool}
    (hα : ∀ v : Fin J.n, α v.val = decide (v ∈ S)) :
    ((List.finRange J.n).map J.dLit).countP (fun y => y.eval α) = S.card := by
  simp only [List.countP_map, Function.comp_def]
  have h2 : ∀ v : Fin J.n, (Graph.dLit J v).eval α = decide (v ∈ S) := fun v => by
    simp [Graph.dLit, Lit.eval, hα v]
  simp only [h2]
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext v
  simp

/-! ## Splitting the constraints -/

/-- `Sat` of `pdGamma` is the conjunction of its three parts. -/
theorem pdGamma_sat_iff (J : Graph) (Q : List (Finset (Fin J.n))) (β : ℕ → Bool) :
    (pdGamma J Q).Sat β ↔
      (pdEdgeCl J).Sat β ∧ (pdQCl J Q).Sat β ∧
        ∀ l ∈ pdLists J, l.countP (fun y => y.eval β) ≤ 1 := by
  rw [pdGamma_eq, Constraints.Sat, sat_append]
  simp only [and_assoc]

/-! ## Soundness: from a satisfying assignment to an orientation -/

/-- Orient `e` out of its first end if `t_{e,a}` is true, else out of its
second end. For a loop both ends are equal. -/
noncomputable def pdOutEnd (J : Graph) (α : ℕ → Bool) (e : Fin J.m) : Fin J.n :=
  if (J.tALit e).eval α then (Quot.out (J.ends e)).1 else (Quot.out (J.ends e)).2

-- proof of `pdOutEnd_mem` by claude-haiku (fallback, compile round 1)
/-- `pdOutEnd` is an end: `show _ ∈ J.ends e`, `rw [pdEnds_eq]`, unfold
`pdOutEnd`, `split_ifs`, `Sym2.mem_mk_left` / `Sym2.mem_mk_right`. -/
theorem pdOutEnd_mem (J : Graph) (α : ℕ → Bool) (e : Fin J.m) :
    pdOutEnd J α e ∈ J.toM.ends e := by
  show pdOutEnd J α e ∈ J.ends e
  rw [pdEnds_eq J e]
  unfold pdOutEnd
  split_ifs
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

-- proof of `pdEdgeOut_one_le_loop` by claude-haiku (fallback, compile round 2)
/-- A loop of `J - S` oriented out of `v` makes `¬d_v` true.
Proof: `pdOutEnd` is `a` in both branches (`h`), so `a = v`; rewrite with
`pdEdgeOut_loop` and `if_pos`; `countP [¬d_v] = 1` since
`(¬d_v).eval α = !α v = !decide (v ∈ S) = true` (`lit_eval_neg`,
`Graph.dLit`, `Lit.eval`, `hα`), and `v = a ∉ S` by `pdMem_edgesIn_iff`. -/
theorem pdEdgeOut_one_le_loop (J : Graph) (S : Finset (Fin J.n)) {α : ℕ → Bool}
    (hα : ∀ v : Fin J.n, α v.val = decide (v ∈ S)) (v : Fin J.n) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2)
    (he : e ∈ J.toM.edgesIn (univ \ S)) (hv : pdOutEnd J α e = v) :
    1 ≤ (pdEdgeOut J v e).countP (fun y => y.eval α) := by
  have ha : pdOutEnd J α e = (Quot.out (J.ends e)).1 := by
    unfold pdOutEnd
    split_ifs
    · rfl
    · exact h.symm
  have hv1 : (Quot.out (J.ends e)).1 = v := by
    rw [← ha]
    exact hv
  have hvS : v ∉ S := by
    have := (pdMem_edgesIn_iff J S e).mp he
    rw [← hv1]
    exact this.1
  have hd : (Graph.dLit J v).eval α = false := by
    simp [Graph.dLit, Lit.eval, hα v, hvS]
  rw [pdEdgeOut_loop J v e h, if_pos hv1]
  simp [List.countP_cons, lit_eval_neg, hd]

-- proof of `pdEdgeOut_one_le_nonloop` by claude-haiku (fallback, compile round 1)
/-- A non-loop `ab` of `J - S` oriented out of `v` makes `t_{e,v}` true.
Proof: `a, b ∉ S` (`pdMem_edgesIn_iff`), so `d_a`, `d_b` are false (`hα`);
the clauses (`pdEdgeClauses_nonloop`, `sat_cons`) give `z_e` true, then
`t_{e,a} ∨ t_{e,b}` (`lit_eval_neg`). Rewrite with `pdEdgeOut_nonloop`.
If `t_{e,a}` is true, `pdOutEnd = a = v` (`if_pos`) and the first part is
`[t_{e,a}]`, counted once. Otherwise `pdOutEnd = b = v`, `a ≠ v`, the list is
`[t_{e,b}]` and `t_{e,b}` is true. (`List.countP_append`, `List.countP_cons`.) -/
theorem pdEdgeOut_one_le_nonloop (J : Graph) (S : Finset (Fin J.n)) {α : ℕ → Bool}
    (hα : ∀ v : Fin J.n, α v.val = decide (v ∈ S)) (v : Fin J.n) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 ≠ (Quot.out (J.ends e)).2)
    (hsat : (pdEdgeClauses J e).Sat α)
    (he : e ∈ J.toM.edgesIn (univ \ S)) (hv : pdOutEnd J α e = v) :
    1 ≤ (pdEdgeOut J v e).countP (fun y => y.eval α) := by
  obtain ⟨hS1, hS2⟩ := (pdMem_edgesIn_iff J S e).mp he
  have hda : (Graph.dLit J (Quot.out (J.ends e)).1).eval α = false := by
    simp [Graph.dLit, Lit.eval, hα, hS1]
  have hdb : (Graph.dLit J (Quot.out (J.ends e)).2).eval α = false := by
    simp [Graph.dLit, Lit.eval, hα, hS2]
  rw [pdEdgeClauses_nonloop J e h] at hsat
  unfold CNF.Sat at hsat
  have hc1 : ∃ l ∈ [Graph.dLit J (Quot.out (J.ends e)).1, Graph.dLit J (Quot.out (J.ends e)).2,
      J.zLit e], l.eval α = true := hsat _ (by simp)
  have hc2 : ∃ l ∈ [(J.zLit e).neg, J.tALit e, J.tBLit e], l.eval α = true :=
    hsat _ (by simp)
  have hz : (J.zLit e).eval α = true := by
    obtain ⟨l, hl, hev⟩ := hc1
    simp at hl
    rcases hl with rfl | rfl | rfl
    · simp [hda] at hev
    · simp [hdb] at hev
    · exact hev
  have hA_or_B : (J.tALit e).eval α = true ∨ (J.tBLit e).eval α = true := by
    obtain ⟨l, hl, hev⟩ := hc2
    simp at hl
    rcases hl with rfl | rfl | rfl
    · simp [lit_eval_neg, hz] at hev
    · exact Or.inl hev
    · exact Or.inr hev
  rw [pdEdgeOut_nonloop J v e h]
  by_cases hA : (J.tALit e).eval α = true
  · have ha : pdOutEnd J α e = (Quot.out (J.ends e)).1 := by
      unfold pdOutEnd
      rw [if_pos hA]
    have hv1 : (Quot.out (J.ends e)).1 = v := by
      rw [← ha]
      exact hv
    have hne : (Quot.out (J.ends e)).2 ≠ v := fun h2 => h (hv1.trans h2.symm)
    rw [if_pos hv1, if_neg hne]
    simp [List.countP_cons, hA]
  · have hB : (J.tBLit e).eval α = true := hA_or_B.resolve_left hA
    have ha : pdOutEnd J α e = (Quot.out (J.ends e)).2 := by
      unfold pdOutEnd
      rw [if_neg hA]
    have hv2 : (Quot.out (J.ends e)).2 = v := by
      rw [← ha]
      exact hv
    have hne : (Quot.out (J.ends e)).1 ≠ v := fun h1 => h (h1.trans hv2.symm)
    rw [if_neg hne, if_pos hv2]
    simp [List.countP_cons, hB]

-- proof of `pdFilter_card_le_countP` by claude-haiku (fallback, compile round 2)
/-- The edges of `J - S` oriented out of `v` are at most the true
out-literals of `v`: `pdOutLits_eq`, `pdCountP_flatMap_finRange`,
`pdCard_le_sum`; for `e` in the filter (`Finset.mem_filter`) apply
`pdEdgeOut_one_le_loop` or `pdEdgeOut_one_le_nonloop` (`by_cases` loop),
with the clauses of `e` from `pdSat_flatMap` and `List.mem_finRange`. -/
theorem pdFilter_card_le_countP (J : Graph) (S : Finset (Fin J.n)) {α : ℕ → Bool}
    (hα : ∀ v : Fin J.n, α v.val = decide (v ∈ S)) (hsat : (pdEdgeCl J).Sat α)
    (v : Fin J.n) :
    ((J.toM.edgesIn (univ \ S)).filter (fun e => pdOutEnd J α e = v)).card ≤
      (J.outLits v).countP (fun y => y.eval α) := by
  have hsat' : ∀ e : Fin J.m, (pdEdgeClauses J e).Sat α := by
    intro e
    have h := hsat
    unfold pdEdgeCl at h
    rw [pdSat_flatMap] at h
    exact h e (List.mem_finRange e)
  have hpt : ∀ e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => pdOutEnd J α e = v),
      1 ≤ (pdEdgeOut J v e).countP (fun y => y.eval α) := by
    intro e he'
    rw [Finset.mem_filter] at he'
    obtain ⟨he, hv⟩ := he'
    by_cases hl : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
    · exact pdEdgeOut_one_le_loop J S hα v e hl he hv
    · exact pdEdgeOut_one_le_nonloop J S hα v e hl (hsat' e) he hv
  calc _ = ∑ _e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => pdOutEnd J α e = v), 1 :=
        Finset.card_eq_sum_ones _
    _ ≤ ∑ e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => pdOutEnd J α e = v),
          (pdEdgeOut J v e).countP (fun y => y.eval α) := Finset.sum_le_sum hpt
    _ ≤ ∑ e, (pdEdgeOut J v e).countP (fun y => y.eval α) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
    _ = (J.outLits v).countP (fun y => y.eval α) := by
        rw [pdOutLits_eq, pdCountP_flatMap_finRange]

-- proof of `pdOrient_of_sat` by claude-haiku (fallback, compile round 1)
/-- `J - S` is a pseudoforest: `(MGraph.orientation J.toM (univ \ S)).mpr`
with `pdOutEnd J α`, `pdOutEnd_mem`, and for `v` the bound
`pdFilter_card_le_countP` followed by `hamo _ (pdOutLits_mem_lists J v)`. -/
theorem pdOrient_of_sat (J : Graph) (S : Finset (Fin J.n)) {α : ℕ → Bool}
    (hα : ∀ v : Fin J.n, α v.val = decide (v ∈ S)) (hsat : (pdEdgeCl J).Sat α)
    (hamo : ∀ l ∈ pdLists J, l.countP (fun y => y.eval α) ≤ 1) :
    J.toM.InPi 1 (univ \ S) := by
  refine (MGraph.orientation J.toM (univ \ S)).mpr ⟨pdOutEnd J α, fun e _ => pdOutEnd_mem J α e, ?_⟩
  intro v _
  have h := pdFilter_card_le_countP J S hα hsat v
  have h2 := hamo _ (pdOutLits_mem_lists J v)
  omega

-- proof of `pdHit_of_sat` by claude-haiku (fallback, compile round 1)
/-- The `Q` clauses make `S` meet every `q`: `pdQCl_sat_iff`, then
`hα` and `decide_eq_true_iff`. -/
theorem pdHit_of_sat (J : Graph) (Q : List (Finset (Fin J.n))) (S : Finset (Fin J.n))
    {α : ℕ → Bool} (hα : ∀ v : Fin J.n, α v.val = decide (v ∈ S)) (h : (pdQCl J Q).Sat α) :
    ∀ q ∈ Q, ∃ v ∈ q, v ∈ S := by
  intro q hq
  obtain ⟨v, hv, hb⟩ := (pdQCl_sat_iff J Q α).mp h q hq
  refine ⟨v, hv, ?_⟩
  rw [hα v] at hb
  simpa using hb

/-- Soundness: `pdGamma_sat_iff`, then `pdHit_of_sat` and `pdOrient_of_sat`. -/
theorem pdCorrect_forward (J : Graph) (Q : List (Finset (Fin J.n)))
    (S : Finset (Fin J.n)) {α : ℕ → Bool} (hα : ∀ v : Fin J.n, α v.val = decide (v ∈ S))
    (h : (pdGamma J Q).Sat α) :
    (∀ q ∈ Q, ∃ v ∈ q, v ∈ S) ∧ J.toM.InPi 1 (univ \ S) := by
  obtain ⟨hE, hQ, hAmo⟩ := (pdGamma_sat_iff J Q α).mp h
  exact ⟨pdHit_of_sat J Q S hα hQ, pdOrient_of_sat J S hα hE hAmo⟩

/-! ## Completeness: from an orientation to a satisfying assignment -/

/-- The assignment built from `S` and an orientation `o`: `d_v = [v ∈ S]`;
for an edge `e` whose ends `a, b` both avoid `S`, `t_{e,a} = [o e = a]`,
`t_{e,b} = [o e ≠ a]` and `z_e = 1`; every other variable is `0`. -/
noncomputable def pdAssign (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n) :
    ℕ → Bool := fun x =>
  if h : x < J.n then decide ((⟨x, h⟩ : Fin J.n) ∈ S)
  else if h2 : x < J.n + 3 * J.m then
    let e : Fin J.m := ⟨(x - J.n) / 3, by omega⟩
    let p := Quot.out (J.ends e)
    let inX : Bool := decide (p.1 ∉ S ∧ p.2 ∉ S)
    if (x - J.n) % 3 = 0 then inX && decide (o e = p.1)
    else if (x - J.n) % 3 = 1 then inX && !decide (o e = p.1)
    else inX
  else false

-- proof of `pdAssign_d` by claude-haiku (fallback, compile round 1)
/-- On `d`-variables: unfold `pdAssign`, `dif_pos v.isLt`. -/
theorem pdAssign_d (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n) (v : Fin J.n) :
    pdAssign J S o v.val = decide (v ∈ S) := by
  unfold pdAssign
  rw [dif_pos v.isLt]

-- proof of `pdAssign_dLit` by claude-haiku (fallback, compile round 1)
/-- `d_v` evaluates to `[v ∈ S]`: `Graph.dLit`, `Lit.eval`, `pdAssign_d`. -/
theorem pdAssign_dLit (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (v : Fin J.n) : (J.dLit v).eval (pdAssign J S o) = decide (v ∈ S) := by
  simp [Graph.dLit, Lit.eval, pdAssign_d]

-- proof of `pdAssign_tA` by claude-haiku (fallback, compile round 2)
/-- `t_{e,a}`: unfold `Graph.tALit`, `Lit.eval`, `pdAssign`; `dif_neg`
(`¬ n + 3e < n`), `dif_pos` (`n + 3e < n + 3m`); the edge index is
`(n + 3e - n) / 3 = e` (`Fin.ext`, `omega`) and the residue is `0`
(`omega`). -/
theorem pdAssign_tA (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n) (e : Fin J.m) :
    (J.tALit e).eval (pdAssign J S o) =
      (decide ((Quot.out (J.ends e)).1 ∉ S ∧ (Quot.out (J.ends e)).2 ∉ S) &&
        decide (o e = (Quot.out (J.ends e)).1)) := by
  have h1 : ¬ (J.n + 3 * e.val < J.n) := by omega
  have h2 : J.n + 3 * e.val < J.n + 3 * J.m := by have := e.isLt; omega
  have hidx : (J.n + 3 * e.val - J.n) / 3 = e.val := by omega
  have hmod : (J.n + 3 * e.val - J.n) % 3 = 0 := by omega
  have he : (⟨(J.n + 3 * e.val - J.n) / 3, by omega⟩ : Fin J.m) = e := Fin.ext hidx
  simp only [Graph.tALit, Lit.eval, pdAssign, dif_neg h1, dif_pos h2, if_true, hmod, he]

-- proof of `pdAssign_tB` by claude-haiku (fallback, compile round 2)
/-- `t_{e,b}`: as `pdAssign_tA`, with residue `1`. -/
theorem pdAssign_tB (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n) (e : Fin J.m) :
    (J.tBLit e).eval (pdAssign J S o) =
      (decide ((Quot.out (J.ends e)).1 ∉ S ∧ (Quot.out (J.ends e)).2 ∉ S) &&
        !decide (o e = (Quot.out (J.ends e)).1)) := by
  have h1 : ¬ (J.n + 3 * e.val + 1 < J.n) := by omega
  have h2 : J.n + 3 * e.val + 1 < J.n + 3 * J.m := by have := e.isLt; omega
  have hidx : (J.n + 3 * e.val + 1 - J.n) / 3 = e.val := by omega
  have hmod : (J.n + 3 * e.val + 1 - J.n) % 3 = 1 := by omega
  have he : (⟨(J.n + 3 * e.val + 1 - J.n) / 3, by omega⟩ : Fin J.m) = e := Fin.ext hidx
  simp only [Graph.tBLit, Lit.eval, pdAssign, dif_neg h1, dif_pos h2, ite_true, hmod, he]
  simp

-- proof of `pdAssign_z` by claude-haiku (fallback, compile round 1)
/-- `z_e`: as `pdAssign_tA`, with residue `2`. -/
theorem pdAssign_z (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n) (e : Fin J.m) :
    (J.zLit e).eval (pdAssign J S o) =
      decide ((Quot.out (J.ends e)).1 ∉ S ∧ (Quot.out (J.ends e)).2 ∉ S) := by
  have h1 : ¬ (J.n + 3 * e.val + 2 < J.n) := by omega
  have h2 : J.n + 3 * e.val + 2 < J.n + 3 * J.m := by have := e.isLt; omega
  have hidx : (J.n + 3 * e.val + 2 - J.n) / 3 = e.val := by omega
  have hmod : (J.n + 3 * e.val + 2 - J.n) % 3 = 2 := by omega
  have he : (⟨(J.n + 3 * e.val + 2 - J.n) / 3, by omega⟩ : Fin J.m) = e := Fin.ext hidx
  simp only [Graph.zLit, Lit.eval, pdAssign, dif_neg h1, dif_pos h2, ite_true, hmod, he]
  simp

-- proof of `pdAssign_edgeClauses_sat` by claude-haiku (fallback, compile round 4)
/-- The edge clauses hold. `by_cases` loop (`pdEdgeClauses_loop`: nothing to
show). Non-loop: `pdEdgeClauses_nonloop`, `sat_cons`; clause 1: if `a ∈ S`
take `d_a`, if `b ∈ S` take `d_b`, else `z_e` (`pdAssign_dLit`,
`pdAssign_z`); clause 2: if both avoid `S` then `t_{e,a}` or `t_{e,b}` by
`o e = a` or not (`pdAssign_tA`, `pdAssign_tB`), else `¬z_e`
(`lit_eval_neg`, `pdAssign_z`). -/
theorem pdAssign_edgeClauses_sat (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (e : Fin J.m) : (pdEdgeClauses J e).Sat (pdAssign J S o) := by
  unfold pdEdgeClauses
  dsimp only
  split_ifs with hl
  · intro c hc
    simp at hc
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · by_cases ha : (Quot.out (J.ends e)).1 ∈ S
      · exact ⟨J.dLit (Quot.out (J.ends e)).1, by simp, by rw [pdAssign_dLit]; simp [ha]⟩
      · by_cases hb : (Quot.out (J.ends e)).2 ∈ S
        · exact ⟨J.dLit (Quot.out (J.ends e)).2, by simp, by rw [pdAssign_dLit]; simp [hb]⟩
        · exact ⟨J.zLit e, by simp, by rw [pdAssign_z]; simp [ha, hb]⟩
    · by_cases hin : (Quot.out (J.ends e)).1 ∉ S ∧ (Quot.out (J.ends e)).2 ∉ S
      · by_cases ho : o e = (Quot.out (J.ends e)).1
        · exact ⟨J.tALit e, by simp, by rw [pdAssign_tA]; simp [hin, ho]⟩
        · exact ⟨J.tBLit e, by simp, by rw [pdAssign_tB]; simp [hin, ho]⟩
      · exact ⟨(J.zLit e).neg, by simp, by rw [lit_eval_neg, pdAssign_z]; simp [hin]⟩

-- proof of `pdAssign_edgeCl_sat` by claude-haiku (fallback, compile round 2)
/-- `pdSat_flatMap` with `pdAssign_edgeClauses_sat`. -/
theorem pdAssign_edgeCl_sat (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n) :
    (pdEdgeCl J).Sat (pdAssign J S o) := by
  unfold pdEdgeCl
  exact (pdSat_flatMap _ _ _).mpr (fun i _ => pdAssign_edgeClauses_sat J S o i)

-- proof of `pdAssign_edgeOut_le_loop` by claude-haiku (fallback, compile round 5)
/-- A loop: `pdEdgeOut_loop`. If `a ≠ v` the list is empty. If `a = v`, the
literal `¬d_v` is true iff `v ∉ S` (`lit_eval_neg`, `pdAssign_dLit`); then
`e ∈ J - S` (`pdMem_edgesIn_iff`, `h`), so `o e ∈ ends e = s(a, a)`
(`ho`, `pdEnds_eq`, `Sym2.mem_iff`) gives `o e = a = v` and `e` is in the
filter (`Finset.mem_filter`, `if_pos`). -/
theorem pdAssign_edgeOut_le_loop (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (ho : ∀ e ∈ J.toM.edgesIn (univ \ S), o e ∈ J.toM.ends e) (v : Fin J.n) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2) :
    (pdEdgeOut J v e).countP (fun y => y.eval (pdAssign J S o)) ≤
      if e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => o e = v) then 1 else 0 := by
  rw [pdEdgeOut_loop J v e h]
  by_cases hav : (Quot.out (J.ends e)).1 = v
  · rw [if_pos hav]
    by_cases hvS : v ∈ S
    · have hz : (J.dLit v).neg.eval (pdAssign J S o) = false := by
        rw [lit_eval_neg, pdAssign_dLit]; simp [hvS]
      simp [List.countP_cons, hz]
    · have hmem : e ∈ J.toM.edgesIn (univ \ S) :=
        (pdMem_edgesIn_iff J S e).mpr ⟨by rw [hav]; exact hvS, by rw [← h, hav]; exact hvS⟩
      have hoe : o e ∈ J.ends e := ho e hmem
      rw [pdEnds_eq J e] at hoe
      have hov : o e = v := by
        rcases Sym2.mem_iff.mp hoe with h1 | h1
        · rw [h1, hav]
        · rw [h1, ← h, hav]
      have hfilt : e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => o e = v) :=
        Finset.mem_filter.mpr ⟨hmem, hov⟩
      have hz : (J.dLit v).neg.eval (pdAssign J S o) = true := by
        rw [lit_eval_neg, pdAssign_dLit]; simp [hvS]
      rw [if_pos hfilt]
      simp [List.countP_cons, hz]
  · rw [if_neg hav]
    simp

-- proof of `pdAssign_edgeOut_le_nonloop` by claude-haiku (fallback, compile round 4)
/-- A non-loop `ab`: `pdEdgeOut_nonloop`, `List.countP_append`, `split_ifs`
on `a = v`, `b = v` (not both, `h`), `pdAssign_tA`, `pdAssign_tB`. The
literal `t_{e,a}` is true iff `e ∈ J - S` and `o e = a`; `t_{e,b}` is true iff
`e ∈ J - S` and `o e ≠ a`, and then `o e = b` because `o e ∈ s(a, b)`
(`ho`, `pdEnds_eq`, `Sym2.mem_iff`). So the count is at most
`[e ∈ J - S ∧ o e = v]` (`pdMem_edgesIn_iff`, `Finset.mem_filter`). -/
theorem pdAssign_edgeOut_le_nonloop (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (ho : ∀ e ∈ J.toM.edgesIn (univ \ S), o e ∈ J.toM.ends e) (v : Fin J.n) (e : Fin J.m)
    (h : (Quot.out (J.ends e)).1 ≠ (Quot.out (J.ends e)).2) :
    (pdEdgeOut J v e).countP (fun y => y.eval (pdAssign J S o)) ≤
      if e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => o e = v) then 1 else 0 := by
  rw [pdEdgeOut_nonloop J v e h]
  by_cases hav : (Quot.out (J.ends e)).1 = v <;> by_cases hbv : (Quot.out (J.ends e)).2 = v
  · exact absurd (hav.trans hbv.symm) h
  · rw [if_pos hav, if_neg hbv, List.append_nil]
    by_cases hT : (J.tALit e).eval (pdAssign J S o) = true
    · have hT0 := hT
      rw [pdAssign_tA] at hT0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hT0
      obtain ⟨⟨h1, h2⟩, h3⟩ := hT0
      have hmem : e ∈ J.toM.edgesIn (univ \ S) := (pdMem_edgesIn_iff J S e).mpr ⟨h1, h2⟩
      have hfilt : e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => o e = v) :=
        Finset.mem_filter.mpr ⟨hmem, h3.trans hav⟩
      rw [if_pos hfilt]
      simp [List.countP_cons, hT]
    · simp [List.countP_cons, hT]
  · rw [if_neg hav, if_pos hbv, List.nil_append]
    by_cases hT : (J.tBLit e).eval (pdAssign J S o) = true
    · have hT0 := hT
      rw [pdAssign_tB] at hT0
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hT0
      obtain ⟨⟨h1, h2⟩, h3⟩ := hT0
      have hmem : e ∈ J.toM.edgesIn (univ \ S) := (pdMem_edgesIn_iff J S e).mpr ⟨h1, h2⟩
      have hoe : o e ∈ J.ends e := ho e hmem
      rw [pdEnds_eq J e, Sym2.mem_iff] at hoe
      have hob : o e = v := by
        rcases hoe with h4 | h4
        · exact absurd h4 h3
        · exact h4.trans hbv
      have hfilt : e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => o e = v) :=
        Finset.mem_filter.mpr ⟨hmem, hob⟩
      rw [if_pos hfilt]
      simp [List.countP_cons, hT]
    · simp [List.countP_cons, hT]
  · rw [if_neg hav, if_neg hbv]
    simp

-- proof of `pdAssign_outLits_le` by claude-haiku (fallback, compile round 2)
/-- The true out-literals of `v` are at most the edges of `J - S` oriented
out of `v`: `pdOutLits_eq`, `pdCountP_flatMap_finRange`, `pdSum_le_card`,
and per edge `pdAssign_edgeOut_le_loop` / `_nonloop` (`by_cases` loop). -/
theorem pdAssign_outLits_le (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (ho : ∀ e ∈ J.toM.edgesIn (univ \ S), o e ∈ J.toM.ends e) (v : Fin J.n) :
    (J.outLits v).countP (fun y => y.eval (pdAssign J S o)) ≤
      ((J.toM.edgesIn (univ \ S)).filter (fun e => o e = v)).card := by
  rw [pdOutLits_eq, pdCountP_flatMap_finRange]
  have hle : ∀ e : Fin J.m, (pdEdgeOut J v e).countP (fun y => y.eval (pdAssign J S o)) ≤
      if e ∈ (J.toM.edgesIn (univ \ S)).filter (fun e => o e = v) then 1 else 0 := by
    intro e
    by_cases h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
    · exact pdAssign_edgeOut_le_loop J S o ho v e h
    · exact pdAssign_edgeOut_le_nonloop J S o ho v e h
  exact pdSum_le_card _ _ hle

-- proof of `pdFilter_card_zero` by claude-haiku (fallback, compile round 2)
/-- No edge of `J - S` is oriented out of `v ∈ S`: an `e` in the filter has
`o e = v ∈ ends e` (`ho`), and every end of `e` is in `univ \ S`
(`MGraph.edgesIn`, `Finset.mem_filter`), contradicting `v ∈ S`
(`Finset.card_eq_zero`, `Finset.filter_eq_empty_iff`). -/
theorem pdFilter_card_zero (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (ho : ∀ e ∈ J.toM.edgesIn (univ \ S), o e ∈ J.toM.ends e) {v : Fin J.n} (hv : v ∈ S) :
    ((J.toM.edgesIn (univ \ S)).filter (fun e => o e = v)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hov
  have hS := (pdMem_edgesIn_iff J S e).mp he
  have hoe : o e ∈ J.ends e := ho e he
  rw [pdEnds_eq J e, Sym2.mem_iff, hov] at hoe
  rcases hoe with h4 | h4
  · exact hS.1 (by rw [← h4]; exact hv)
  · exact hS.2 (by rw [← h4]; exact hv)

-- proof of `pdAssign_amo_ok` by claude-haiku (fallback, compile round 2)
/-- Every chain has at most one true literal: `pdLists_mem` gives
`l = outLits v`; `pdAssign_outLits_le`, then `hc` if `v ∉ S`
(`Finset.mem_sdiff`) or `pdFilter_card_zero` if `v ∈ S`. -/
theorem pdAssign_amo_ok (J : Graph) (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (ho : ∀ e ∈ J.toM.edgesIn (univ \ S), o e ∈ J.toM.ends e)
    (hc : ∀ v ∈ univ \ S, ((J.toM.edgesIn (univ \ S)).filter (fun e => o e = v)).card ≤ 1) :
    ∀ l ∈ pdLists J, l.countP (fun y => y.eval (pdAssign J S o)) ≤ 1 := by
  intro l hl
  obtain ⟨v, rfl⟩ := (pdLists_mem J l).mp hl
  refine le_trans (pdAssign_outLits_le J S o ho v) ?_
  by_cases hv : v ∈ S
  · rw [pdFilter_card_zero J S o ho hv]
    exact Nat.zero_le _
  · exact hc v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)

-- proof of `pdAssign_qCl_sat` by claude-haiku (fallback, compile round 2)
/-- The `Q` clauses hold: `pdQCl_sat_iff`, `pdAssign_d`, `decide_eq_true`. -/
theorem pdAssign_qCl_sat (J : Graph) (Q : List (Finset (Fin J.n))) (S : Finset (Fin J.n))
    (o : Fin J.m → Fin J.n) (hhit : ∀ q ∈ Q, ∃ v ∈ q, v ∈ S) :
    (pdQCl J Q).Sat (pdAssign J S o) := by
  rw [pdQCl_sat_iff]
  intro q hq
  obtain ⟨v, hv, hS⟩ := hhit q hq
  exact ⟨v, hv, by rw [pdAssign_d]; simp [hS]⟩

/-- Completeness given an orientation: `pdAssign` satisfies the three
parts (`pdAssign_edgeCl_sat`, `pdAssign_qCl_sat`, `pdAssign_amo_ok`). -/
theorem pdSat_of_orient (J : Graph) (Q : List (Finset (Fin J.n)))
    (S : Finset (Fin J.n)) (o : Fin J.m → Fin J.n)
    (hhit : ∀ q ∈ Q, ∃ v ∈ q, v ∈ S)
    (ho : ∀ e ∈ J.toM.edgesIn (univ \ S), o e ∈ J.toM.ends e)
    (hc : ∀ v ∈ univ \ S, ((J.toM.edgesIn (univ \ S)).filter (fun e => o e = v)).card ≤ 1) :
    ∃ α : ℕ → Bool, (∀ v : Fin J.n, α v.val = decide (v ∈ S)) ∧ (pdGamma J Q).Sat α :=
  ⟨pdAssign J S o, pdAssign_d J S o, (pdGamma_sat_iff J Q _).mpr
    ⟨pdAssign_edgeCl_sat J S o, pdAssign_qCl_sat J Q S o hhit, pdAssign_amo_ok J S o ho hc⟩⟩

/-- Completeness: `(MGraph.orientation J.toM (univ \ S)).mp` gives `o`, then
`pdSat_of_orient`. -/
theorem pdCorrect_backward (J : Graph) (Q : List (Finset (Fin J.n)))
    (S : Finset (Fin J.n))
    (h : (∀ q ∈ Q, ∃ v ∈ q, v ∈ S) ∧ J.toM.InPi 1 (univ \ S)) :
    ∃ α : ℕ → Bool, (∀ v : Fin J.n, α v.val = decide (v ∈ S)) ∧ (pdGamma J Q).Sat α := by
  obtain ⟨hhit, hpi⟩ := h
  obtain ⟨o, ho, hc⟩ := (MGraph.orientation J.toM (univ \ S)).mp hpi
  exact pdSat_of_orient J Q S o hhit ho hc

/-! ## Literal occurrences -/

/-- At most six literals in the clauses of an edge. -/
theorem pdEdgeClauses_occ (J : Graph) (e : Fin J.m) :
    ((pdEdgeClauses J e).map List.length).sum ≤ 6 := by
  by_cases h : (Quot.out (J.ends e)).1 = (Quot.out (J.ends e)).2
  · rw [pdEdgeClauses_loop J e h]; simp
  · rw [pdEdgeClauses_nonloop J e h]; simp

/-- At most `6m` literals in the edge clauses. -/
theorem pdEdgeCl_occ (J : Graph) : ((pdEdgeCl J).map List.length).sum ≤ 6 * J.m := by
  unfold pdEdgeCl
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  calc ((List.finRange J.m).map (List.sum ∘ fun e => (pdEdgeClauses J e).map List.length)).sum
      ≤ ((List.finRange J.m).map (fun _ => 6)).sum :=
        List.sum_le_sum (fun e _ => pdEdgeClauses_occ J e)
    _ = 6 * J.m := by simp [mul_comm]

/-- At most `2|Q|` literals in the `Q` clauses. -/
theorem pdQCl_occ (J : Graph) (Q : List (Finset (Fin J.n))) (hQ : ∀ q ∈ Q, q.card ≤ 2) :
    ((pdQCl J Q).map List.length).sum ≤ 2 * Q.length := by
  unfold pdQCl
  rw [List.map_map]
  calc (Q.map (List.length ∘ fun q => q.toList.map J.dLit)).sum ≤ (Q.map (fun _ => 2)).sum :=
        List.sum_le_sum (fun q hq => by simpa using hQ q hq)
    _ = 2 * Q.length := by simp [mul_comm]

/-! ## The four targets -/

namespace Proved

theorem pdGamma_size (J : Graph) (Q : List (Finset (Fin J.n))) (hQ : ∀ q ∈ Q, q.card ≤ 2) :
    (pdGamma J Q).VarsLt (pdVars J) ∧ pdVars J ≤ 3 * (J.n + J.m) ∧
      (pdGamma J Q).occ ≤ 8 * (J.n + J.m) + 2 * Q.length := by
  refine ⟨⟨(varsLt_append _ _ _).2 ⟨pdEdgeCl_varsLt J,
      varsLt_mono (by unfold pdVars; omega) (pdQCl_varsLt J Q)⟩, pdLists_vars J⟩,
    by unfold pdVars; omega, ?_⟩
  rw [pdGamma_eq]
  unfold Constraints.occ
  simp only [List.map_append, List.sum_append]
  have h1 := pdEdgeCl_occ J
  have h2 := pdQCl_occ J Q hQ
  have h3 := pdLists_length_sum J
  omega

theorem pdGamma_correct (J : Graph) (Q : List (Finset (Fin J.n))) (S : Finset (Fin J.n)) :
    (∃ α : ℕ → Bool, (∀ v : Fin J.n, α v.val = decide (v ∈ S)) ∧ (pdGamma J Q).Sat α) ↔
      ((∀ q ∈ Q, ∃ v ∈ q, v ∈ S) ∧ J.toM.InPi 1 (univ \ S)) := by
  constructor
  · rintro ⟨α, hα, h⟩
    exact pdCorrect_forward J Q S hα h
  · exact pdCorrect_backward J Q S

end Proved

end SubexpDeletion
