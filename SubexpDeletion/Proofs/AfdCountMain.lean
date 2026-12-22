module

public import SubexpDeletion.AfdCount
public import SubexpDeletion.CnfBasic
public import SubexpDeletion.Proofs.MarkersParity
public import SubexpDeletion.Proofs.PdCnfMain

@[expose] public section

/-!
# Proofs for `lem:afd-count` (`afdGamma_size`, `afdGamma_count`,
`afdGamma_restrict_odd`)

Plan. Write `p = Quot.out (J.ends e)` and `N₀ = 3n + m = afdVars J` (the
variables `s, μ, c, y`).

* The clauses of `afdGamma` are `afdVertCl ++ afdEdgeCl ++ afdQCl` (`rfl`),
  and there are no at-most-one constraints.
* Clause semantics: vertex clauses say `μ_v → s_v`, `c_v → s_v`,
  `μ_v → c_v`; edge clauses say `y_e = s_{p₁} ∧ s_{p₂}` (also for a loop)
  and `y_e → c_{p₁} = c_{p₂}`; `Q` clauses say every `q` has a vertex with
  `s_v` false.
* Linear forms: for a satisfying assignment with `s = [· ∈ X]`,
  `μ = [· ∈ M]`, the three forms take the values `|X|`,
  `|M| + |E(J[X])|` and `w(X, M)` (`afdForms_val`).
* Fix `(X, M)`. The satisfying assignments with `s = [· ∈ X]`,
  `μ = [· ∈ M]` are in bijection with the colour classes
  `C = {v | c_v}` with `M ⊆ C ⊆ X`, `C` a union of components of `J[X]`,
  if `V \ X` hits `Q`, and there are none otherwise (`afdCnt_eq`).
* The number of colour classes is odd iff `M ⊆ X` meets every component
  (`afdColour_parity`, as in `markers_parity`).
* The sum over the bins `a ∈ [|V| - k', |V|]` of `N_{(a, a+j, t)}` counts
  the satisfying assignments whose `(X, M)` has `|V \ X| ≤ k'`,
  `|M| + |E(J[X])| = |X| + j` and `w(X, M) = t` (`afdSum_bins`). Restricting
  by `afdFix` selects one `(X, M)`; splitting by `(X, M)` and taking
  parities (`afdSum_mod_two`) gives `afdGamma_count`.
-/

open Finset

namespace SubexpDeletion

/-- The variables `s, μ, c, y` are below `N₀ = 3n + m`. -/
def afdN0 (J : Graph) : ℕ := 3 * J.n + J.m

/-! ## The pieces of the formula -/

/-- The vertex clauses. -/
def afdVertCl (J : Graph) : CNF := (List.finRange J.n).flatMap (fun v =>
    [[(J.muLit v).neg, J.sLit v], [(J.cLit v).neg, J.sLit v], [(J.muLit v).neg, J.cLit v]])

open Classical in
/-- The clauses of edge `e`. -/
noncomputable def afdEdgeClauses (J : Graph) (e : Fin J.m) : CNF :=
  let p := Quot.out (J.ends e)
  let y := J.yLit e
  (if p.1 = p.2 then [[y.neg, J.sLit p.1], [y, (J.sLit p.1).neg]]
   else [[y.neg, J.sLit p.1], [y.neg, J.sLit p.2], [y, (J.sLit p.1).neg, (J.sLit p.2).neg]]) ++
  [[y.neg, (J.cLit p.1).neg, J.cLit p.2], [y.neg, J.cLit p.1, (J.cLit p.2).neg]]

/-- All edge clauses. -/
noncomputable def afdEdgeCl (J : Graph) : CNF := (List.finRange J.m).flatMap (afdEdgeClauses J)

/-- The clauses of `Q`. -/
noncomputable def afdQCl (J : Graph) (Q : List (Finset (Fin J.n))) : CNF :=
  Q.map (fun q => q.toList.map (fun v => (J.sLit v).neg))

/-- The clauses of `afdGamma` in terms of the pieces. -/
theorem afdGamma_cls (J : Graph) (Q : List (Finset (Fin J.n))) :
    (afdGamma J Q).cls = afdVertCl J ++ afdEdgeCl J ++ afdQCl J Q := rfl

/-- `afdGamma` has no at-most-one constraints. -/
theorem afdGamma_amo (J : Graph) (Q : List (Finset (Fin J.n))) : (afdGamma J Q).amo = [] := rfl

/-- `Sat` of `afdGamma`, piece by piece. -/
theorem afdGamma_sat_iff (J : Graph) (Q : List (Finset (Fin J.n))) (β : ℕ → Bool) :
    (afdGamma J Q).Sat β ↔
      CNF.Sat β (afdVertCl J) ∧ CNF.Sat β (afdEdgeCl J) ∧ CNF.Sat β (afdQCl J Q) := by
  unfold Constraints.Sat
  rw [afdGamma_cls, afdGamma_amo]
  simp only [sat_append, List.not_mem_nil, false_implies, implies_true, and_true, and_assoc]

/-! ## Clause semantics -/

/-- Vertex clauses: `μ_v → s_v`, `c_v → s_v`, `μ_v → c_v`.
Proof: `afdVertCl`, `pdSat_flatMap`, `List.mem_finRange`; `sat_cons` three
times; unfold `Lit.eval`, `Lit.neg`, `Graph.sLit`, `Graph.muLit`, `Graph.cLit`;
`List.mem_cons`, `exists_eq_or_imp`; cases on the Booleans (`simp`, `tauto`). -/
theorem afdVertCl_sat_iff (J : Graph) (β : ℕ → Bool) :
    CNF.Sat β (afdVertCl J) ↔ ∀ v : Fin J.n,
      (β (J.n + v) = true → β v = true) ∧ (β (2 * J.n + v) = true → β v = true) ∧
        (β (J.n + v) = true → β (2 * J.n + v) = true) := by
  unfold afdVertCl
  rw [pdSat_flatMap]
  simp only [List.mem_finRange, true_implies, CNF.Sat, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Lit.eval, Lit.neg,
      Graph.muLit, Graph.sLit, Graph.cLit]
  apply forall_congr'; intro v
  cases β (J.n + v) <;> cases β v <;> cases β (2 * J.n + v) <;> simp

/-- Edge clauses of `e`: `y_e = s_{p₁} ∧ s_{p₂}` and `y_e → c_{p₁} = c_{p₂}`.
Proof: `unfold afdEdgeClauses`, `dsimp only`; `split_ifs with hp`. Loop (`p.1 = p.2`, rewrite
it everywhere): clauses `¬y ∨ s`, `y ∨ ¬s` say `y = s = s && s`, and the
colour condition is trivial. Otherwise the three clauses say `y = s₁ && s₂`.
In both cases the last two clauses say `y → (c₁ ↔ c₂)`. Use `sat_append`,
`sat_cons`, `Lit.eval`, `Lit.neg`, `Graph.yLit`, `Graph.sLit`, `Graph.cLit`,
then case analysis on the Booleans. -/
theorem afdEdgeClauses_sat_iff (J : Graph) (β : ℕ → Bool) (e : Fin J.m) :
    CNF.Sat β (afdEdgeClauses J e) ↔
      β (3 * J.n + e) = (β (Quot.out (J.ends e)).1 && β (Quot.out (J.ends e)).2) ∧
        (β (3 * J.n + e) = true →
          β (2 * J.n + (Quot.out (J.ends e)).1) = β (2 * J.n + (Quot.out (J.ends e)).2)) := by
  unfold afdEdgeClauses
  dsimp only
  split_ifs with hp
  · rw [hp]
    simp only [CNF.Sat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Lit.eval, Lit.neg,
      Graph.yLit, Graph.sLit, Graph.cLit, Bool.and_self, or_assoc]
    cases β (3 * J.n + e) <;> cases β ((Quot.out (J.ends e)).2) <;>
      cases β (2 * J.n + (Quot.out (J.ends e)).2) <;> simp
  · simp only [CNF.Sat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, Lit.eval, Lit.neg,
      Graph.yLit, Graph.sLit, Graph.cLit, or_assoc]
    cases β (3 * J.n + e) <;> cases β ((Quot.out (J.ends e)).1) <;>
      cases β ((Quot.out (J.ends e)).2) <;> cases β (2 * J.n + (Quot.out (J.ends e)).1) <;>
      cases β (2 * J.n + (Quot.out (J.ends e)).2) <;> simp

-- proof of `afdEdgeCl_sat_iff` by claude-haiku (fallback, compile round 1)
/-- All edge clauses.
Proof: `afdEdgeCl`, `pdSat_flatMap`, `List.mem_finRange`, `afdEdgeClauses_sat_iff`. -/
theorem afdEdgeCl_sat_iff (J : Graph) (β : ℕ → Bool) :
    CNF.Sat β (afdEdgeCl J) ↔ ∀ e : Fin J.m,
      β (3 * J.n + e) = (β (Quot.out (J.ends e)).1 && β (Quot.out (J.ends e)).2) ∧
        (β (3 * J.n + e) = true →
          β (2 * J.n + (Quot.out (J.ends e)).1) = β (2 * J.n + (Quot.out (J.ends e)).2)) := by
  unfold afdEdgeCl
  rw [pdSat_flatMap]
  constructor
  · intro h e
    exact (afdEdgeClauses_sat_iff J β e).1 (h e (List.mem_finRange e))
  · intro h e _
    exact (afdEdgeClauses_sat_iff J β e).2 (h e)

-- proof of `afdQCl_sat_iff` by claude-haiku (fallback, compile round 1)
/-- `Q` clauses: every `q ∈ Q` has a vertex with `s_v` false.
Proof: `afdQCl`, unfold `CNF.Sat`, `List.mem_map`, `Finset.mem_toList`;
`Lit.eval`, `Lit.neg`, `Graph.sLit` (`!β v = true ↔ β v = false`). -/
theorem afdQCl_sat_iff (J : Graph) (Q : List (Finset (Fin J.n))) (β : ℕ → Bool) :
    CNF.Sat β (afdQCl J Q) ↔ ∀ q ∈ Q, ∃ v ∈ q, β v = false := by
  have key : ∀ v : Fin J.n, ((J.sLit v).neg.eval β = true ↔ β v = false) := by
    intro v
    simp [Lit.eval, Lit.neg, Graph.sLit]
  unfold afdQCl CNF.Sat
  constructor
  · intro h q hq
    obtain ⟨l, hl, hev⟩ := h _ (List.mem_map_of_mem hq)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact ⟨v, Finset.mem_toList.mp hv, (key v).1 hev⟩
  · intro h c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    obtain ⟨v, hv, hβ⟩ := h q hq
    exact ⟨(J.sLit v).neg, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, (key v).2 hβ⟩

-- proof of `afdMem_edgesIn_iff` by claude-haiku (fallback, compile round 5)
/-- An edge is in `J[X]` iff both ends of `Quot.out` are in `X`.
Proof: as `pdMem_edgesIn_iff`: `MGraph.edgesIn`, `Graph.toM`,
`Finset.mem_filter`, `pdEnds_eq`, `Sym2.mem_iff`. -/
theorem afdMem_edgesIn_iff (J : Graph) (X : Finset (Fin J.n)) (e : Fin J.m) :
    e ∈ J.toM.edgesIn X ↔ (Quot.out (J.ends e)).1 ∈ X ∧ (Quot.out (J.ends e)).2 ∈ X := by
  have key : ∀ v, v ∈ J.ends e ↔
      (v = (Quot.out (J.ends e)).1 ∨ v = (Quot.out (J.ends e)).2) := by
    intro v
    conv_lhs => rw [pdEnds_eq J e]
    exact Sym2.mem_iff
  have hmem : ∀ e' : Fin J.m, e' ∈ J.toM.edgesIn X ↔ ∀ v ∈ J.ends e', v ∈ X := by
    intro e'
    first
    | (simp [MGraph.edgesIn, Graph.toM]; done)
    | (simp only [MGraph.edgesIn, Graph.toM, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq]; done)
    | (rw [MGraph.edgesIn, Finset.mem_filter]; simp; done)
    | (unfold MGraph.edgesIn Graph.toM; simp [Finset.mem_filter]; done)
    | (simp [MGraph.edgesIn, Graph.toM, Finset.mem_filter, Set.mem_setOf_eq]; done)
    | (simp [MGraph.edgesIn, Graph.toM, Finset.mem_filter]; aesop)
  rw [hmem]
  constructor
  · intro h
    exact ⟨h _ ((key _).mpr (Or.inl rfl)), h _ ((key _).mpr (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩ v hv
    rcases (key v).mp hv with rfl | rfl
    · exact h1
    · exact h2

-- proof of `afdEdgeClosed_iff` by claude-haiku (fallback, compile round 1)
/-- `EdgeClosed` in terms of `Quot.out`.
Proof: `MGraph.EdgeClosed`; the ends of `e` are `p.1, p.2` (`pdEnds_eq`,
`Sym2.mem_iff`, `Graph.toM`); every pair `(u, w)` of ends is one of the four
pairs; `constructor`, `tauto`. -/
theorem afdEdgeClosed_iff (J : Graph) (X C : Finset (Fin J.n)) :
    J.toM.EdgeClosed X C ↔ ∀ e ∈ J.toM.edgesIn X,
      ((Quot.out (J.ends e)).1 ∈ C ↔ (Quot.out (J.ends e)).2 ∈ C) := by
  have key : ∀ e : Fin J.m, ∀ v, v ∈ J.ends e ↔
      (v = (Quot.out (J.ends e)).1 ∨ v = (Quot.out (J.ends e)).2) := by
    intro e v
    conv_lhs => rw [pdEnds_eq J e]
    exact Sym2.mem_iff
  unfold MGraph.EdgeClosed
  constructor
  · intro h e he
    have m1 : (Quot.out (J.ends e)).1 ∈ J.ends e := (key e _).mpr (Or.inl rfl)
    have m2 : (Quot.out (J.ends e)).2 ∈ J.ends e := (key e _).mpr (Or.inr rfl)
    exact h e he _ m1 _ m2
  · intro h e he u hu w hw
    have he' := h e he
    rcases (key e u).mp hu with rfl | rfl <;> rcases (key e w).mp hw with rfl | rfl <;> tauto

/-! ## Form and size of the pieces -/

-- proof of `afdVertCl_width3` by claude-haiku (fallback, compile round 1)
/-- Proof: `afdVertCl`, `pdWidth3_flatMap`; each clause has 2 literals (`simp`). -/
theorem afdVertCl_width3 (J : Graph) : (afdVertCl J).Width3 := by
  unfold afdVertCl
  exact pdWidth3_flatMap _ _ (fun v _ => by simp [CNF.Width3])

-- proof of `afdVertCl_varsLt` by claude-haiku (fallback, compile round 1)
/-- Proof: `afdVertCl`, `pdVarsLt_flatMap`; variables `v`, `n + v`, `2n + v`
with `v < n` are below `3n + m` (`Graph.sLit`, `Lit.neg`, `afdN0`, `omega`). -/
theorem afdVertCl_varsLt (J : Graph) : (afdVertCl J).VarsLt (afdN0 J) := by
  unfold afdVertCl
  refine pdVarsLt_flatMap _ _ _ (fun v _ => ?_)
  have hv : v.val < J.n := v.isLt
  simp [CNF.VarsLt, afdN0, Graph.muLit, Graph.sLit, Graph.cLit, Lit.neg]
  omega

-- proof of `afdVertCl_length` by claude-haiku (fallback, compile round 1)
/-- Proof: `afdVertCl`, `pdLength_flatMap_finRange`, each piece has length 3;
`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`. -/
theorem afdVertCl_length (J : Graph) : (afdVertCl J).length = 3 * J.n := by
  unfold afdVertCl
  rw [pdLength_flatMap_finRange]
  simp [mul_comm]

-- proof of `afdEdgeClauses_width3` by claude-haiku (fallback, compile round 1)
/-- Proof: `unfold afdEdgeClauses`, `dsimp only`, `split_ifs`; every clause has at most 3
literals (`simp [CNF.Width3]`). -/
theorem afdEdgeClauses_width3 (J : Graph) (e : Fin J.m) : (afdEdgeClauses J e).Width3 := by
  unfold afdEdgeClauses
  dsimp only
  split_ifs <;> simp [CNF.Width3]

-- proof of `afdEdgeClauses_varsLt` by claude-haiku (fallback, compile round 1)
/-- Proof: `unfold afdEdgeClauses`, `dsimp only`, `split_ifs`; variables `p.i < n`,
`2n + p.i < 3n`, `3n + e < 3n + m` (`afdN0`, `Graph.sLit`, `Graph.cLit`,
`Graph.yLit`, `Lit.neg`, `omega`). -/
theorem afdEdgeClauses_varsLt (J : Graph) (e : Fin J.m) :
    (afdEdgeClauses J e).VarsLt (afdN0 J) := by
  have he : e.val < J.m := e.isLt
  have hp1 : (Quot.out (J.ends e)).1.val < J.n := (Quot.out (J.ends e)).1.isLt
  have hp2 : (Quot.out (J.ends e)).2.val < J.n := (Quot.out (J.ends e)).2.isLt
  unfold afdEdgeClauses
  dsimp only
  split_ifs <;>
    simp [CNF.VarsLt, afdN0, Graph.yLit, Graph.sLit, Graph.cLit, Lit.neg] <;> omega

-- proof of `afdEdgeClauses_length_le` by claude-haiku (fallback, compile round 1)
/-- Proof: `unfold afdEdgeClauses`, `dsimp only`, `split_ifs`; lengths `2 + 2` and `3 + 2`. -/
theorem afdEdgeClauses_length_le (J : Graph) (e : Fin J.m) : (afdEdgeClauses J e).length ≤ 5 := by
  unfold afdEdgeClauses
  dsimp only
  split_ifs <;> simp

-- proof of `afdEdgeCl_width3` by claude-haiku (fallback, compile round 1)
/-- Proof: `afdEdgeCl`, `pdWidth3_flatMap`, `afdEdgeClauses_width3`. -/
theorem afdEdgeCl_width3 (J : Graph) : (afdEdgeCl J).Width3 := by
  unfold afdEdgeCl
  exact pdWidth3_flatMap _ _ (fun e _ => afdEdgeClauses_width3 J e)

-- proof of `afdEdgeCl_varsLt` by claude-haiku (fallback, compile round 1)
/-- Proof: `afdEdgeCl`, `pdVarsLt_flatMap`, `afdEdgeClauses_varsLt`. -/
theorem afdEdgeCl_varsLt (J : Graph) : (afdEdgeCl J).VarsLt (afdN0 J) := by
  unfold afdEdgeCl
  exact pdVarsLt_flatMap _ _ _ (fun e _ => afdEdgeClauses_varsLt J e)

-- proof of `afdEdgeCl_length_le` by claude-haiku (fallback, compile round 1)
/-- Proof: `afdEdgeCl`, `pdLength_flatMap_finRange`, `Finset.sum_le_sum` with
`afdEdgeClauses_length_le`, `Finset.sum_const`, `Fintype.card_fin`. -/
theorem afdEdgeCl_length_le (J : Graph) : (afdEdgeCl J).length ≤ 5 * J.m := by
  unfold afdEdgeCl
  rw [pdLength_flatMap_finRange]
  calc ∑ e, (afdEdgeClauses J e).length ≤ ∑ _e : Fin J.m, 5 :=
        Finset.sum_le_sum (fun e _ => afdEdgeClauses_length_le J e)
    _ = 5 * J.m := by simp [mul_comm]

-- proof of `afdQCl_width3` by claude-haiku (fallback, compile round 1)
/-- Proof: as `pdQCl_width3`: a clause has `|q| ≤ 2` literals
(`List.length_map`, `Finset.length_toList`). -/
theorem afdQCl_width3 (J : Graph) (Q : List (Finset (Fin J.n))) (hQ : ∀ q ∈ Q, q.card ≤ 2) :
    (afdQCl J Q).Width3 := by
  unfold CNF.Width3 afdQCl
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  have := hQ q hq
  simp only [List.length_map, Finset.length_toList]
  omega

-- proof of `afdQCl_varsLt` by claude-haiku (fallback, compile round 1)
/-- Proof: variables `v < n ≤ 3n + m` (`List.mem_map`, `Lit.neg`, `Graph.sLit`,
`afdN0`, `omega`). -/
theorem afdQCl_varsLt (J : Graph) (Q : List (Finset (Fin J.n))) : (afdQCl J Q).VarsLt (afdN0 J) := by
  unfold CNF.VarsLt afdQCl
  intro c hc l hl
  rw [List.mem_map] at hc
  obtain ⟨q, _, rfl⟩ := hc
  rw [List.mem_map] at hl
  obtain ⟨v, _, rfl⟩ := hl
  show v.val < afdN0 J
  have := v.isLt
  unfold afdN0
  omega

-- proof of `afdQCl_length` by claude-haiku (fallback, compile round 1)
/-- Proof: `afdQCl`, `List.length_map`. -/
theorem afdQCl_length (J : Graph) (Q : List (Finset (Fin J.n))) : (afdQCl J Q).length = Q.length := by
  unfold afdQCl
  simp only [List.length_map]

/-! ## Literal occurrences -/

/-- Six literals per vertex. -/
theorem afdVertCl_occ (J : Graph) : ((afdVertCl J).map List.length).sum ≤ 6 * J.n := by
  unfold afdVertCl
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  calc ((List.finRange J.n).map (List.sum ∘ fun v =>
          ([[(J.muLit v).neg, J.sLit v], [(J.cLit v).neg, J.sLit v],
            [(J.muLit v).neg, J.cLit v]] : CNF).map List.length)).sum
      ≤ ((List.finRange J.n).map (fun _ => 6)).sum :=
        List.sum_le_sum (fun v _ => by simp)
    _ = 6 * J.n := by simp [mul_comm]

/-- At most thirteen literals per edge. -/
theorem afdEdgeClauses_occ (J : Graph) (e : Fin J.m) :
    ((afdEdgeClauses J e).map List.length).sum ≤ 13 := by
  unfold afdEdgeClauses
  dsimp only
  split_ifs <;> simp

/-- At most `13m` literals in the edge clauses. -/
theorem afdEdgeCl_occ (J : Graph) : ((afdEdgeCl J).map List.length).sum ≤ 13 * J.m := by
  unfold afdEdgeCl
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  calc ((List.finRange J.m).map (List.sum ∘ fun e => (afdEdgeClauses J e).map List.length)).sum
      ≤ ((List.finRange J.m).map (fun _ => 13)).sum :=
        List.sum_le_sum (fun e _ => afdEdgeClauses_occ J e)
    _ = 13 * J.m := by simp [mul_comm]

/-- At most `2|Q|` literals in the `Q` clauses. -/
theorem afdQCl_occ (J : Graph) (Q : List (Finset (Fin J.n))) (hQ : ∀ q ∈ Q, q.card ≤ 2) :
    ((afdQCl J Q).map List.length).sum ≤ 2 * Q.length := by
  unfold afdQCl
  rw [List.map_map]
  calc (Q.map (List.length ∘ fun q => q.toList.map (fun v => (J.sLit v).neg))).sum
      ≤ (Q.map (fun _ => 2)).sum :=
        List.sum_le_sum (fun q hq => by simpa using hQ q hq)
    _ = 2 * Q.length := by simp [mul_comm]

/-! ## Linear forms -/

/-- The value of the coefficient list `l` on the variables from `off` on. -/
def afdLv (l : List ℕ) (off : ℕ) (β : ℕ → Bool) : ℕ :=
  ∑ i ∈ range l.length, l.getD i 0 * (β (off + i)).toNat

theorem afdExtend_fin {N : ℕ} (α : Fin N → Bool) (k : Fin N) : CNF.extend α k.val = α k := by
  unfold CNF.extend
  rw [dif_pos k.isLt]

theorem afdFin_ext_of_extend {N : ℕ} {α α' : Fin N → Bool}
    (h : ∀ i < N, CNF.extend α i = CNF.extend α' i) : α = α' := by
  funext k
  exact (afdExtend_fin α k).symm.trans ((h k k.isLt).trans (afdExtend_fin α' k))

theorem afdLinVal_eq {N : ℕ} (l : List ℕ) (hl : l.length ≤ N) (α : Fin N → Bool) :
    linVal N l α = afdLv l 0 (CNF.extend α) := by
  unfold linVal afdLv
  have h1 : ∀ i : Fin N, l.getD i.val 0 * (α i).toNat =
      (fun k => l.getD k 0 * (CNF.extend α (0 + k)).toNat) i.val := by
    intro i; simp [afdExtend_fin]
  rw [Finset.sum_congr rfl (fun i _ => h1 i),
    Fin.sum_univ_eq_sum_range (fun k => l.getD k 0 * (CNF.extend α (0 + k)).toNat) N]
  obtain ⟨d, rfl⟩ : ∃ d, N = l.length + d := ⟨N - l.length, by omega⟩
  rw [Finset.sum_range_add]
  have h2 : ∑ x ∈ range d, l.getD (l.length + x) 0 * (CNF.extend α (0 + (l.length + x))).toNat
      = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [List.getD_eq_default _ _ (by omega)]
    simp
  rw [h2, add_zero]

theorem afdLv_append (l1 l2 : List ℕ) (off : ℕ) (β : ℕ → Bool) :
    afdLv (l1 ++ l2) off β = afdLv l1 off β + afdLv l2 (off + l1.length) β := by
  unfold afdLv
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, add_assoc]

theorem afdLv_replicate (p c off : ℕ) (β : ℕ → Bool) :
    afdLv (List.replicate p c) off β = c * ∑ i ∈ range p, (β (off + i)).toNat := by
  unfold afdLv
  rw [List.length_replicate, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi]

theorem afdLv_ofFn {p : ℕ} (w : Fin p → ℕ) (off : ℕ) (β : ℕ → Bool) :
    afdLv (List.ofFn w) off β = ∑ i : Fin p, w i * (β (off + i)).toNat := by
  unfold afdLv
  rw [List.length_ofFn, ← Fin.sum_univ_eq_sum_range
    (fun i => (List.ofFn w).getD i 0 * (β (off + i)).toNat) p]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [List.getD_eq_getElem?_getD]

-- proof of `afdCard_compl` by claude-haiku (fallback, compile round 1)
/-- `|V \ X| + |X| = n`.
Proof: `Finset.card_sdiff` (`X ⊆ univ`), `Finset.card_univ`, `Fintype.card_fin`,
`Finset.card_le_univ`; `omega`. -/
theorem afdCard_compl (J : Graph) (X : Finset (Fin J.n)) : (univ \ X).card + X.card = J.n := by
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]

/-! ## Colourings and their parity -/

open Classical in
/-- The colour classes allowed for `(X, M)`: `M ⊆ C ⊆ X`, `C` a union of
components of `J[X]`. -/
noncomputable def afdColourSet (J : Graph) (X M : Finset (Fin J.n)) : Finset (Finset (Fin J.n)) :=
  univ.filter (fun C => M ⊆ C ∧ C ⊆ X ∧ J.toM.EdgeClosed X C)

-- proof of `afdColour_mem_iff` by claude-haiku (fallback, compile round 2)
/-- Proof: `afdColourSet`, `Finset.mem_filter`, `Finset.mem_univ`. -/
theorem afdColour_mem_iff (J : Graph) (X M C : Finset (Fin J.n)) :
    C ∈ afdColourSet J X M ↔ M ⊆ C ∧ C ⊆ X ∧ J.toM.EdgeClosed X C := by
  classical
  unfold afdColourSet
  simp

-- proof of `afdEdgeClosed_self` by claude-haiku (fallback, compile round 2)
/-- `X` itself is edge-closed.
Proof: `MGraph.EdgeClosed`: for `e ∈ edgesIn X` both ends are in `X`
(`MGraph.mp_mem_edgesIn`), so both sides of the `↔` hold. -/
theorem afdEdgeClosed_self (J : Graph) (X : Finset (Fin J.n)) : J.toM.EdgeClosed X X := by
  intro e he u hu w hw
  have hall : ∀ v ∈ J.toM.ends e, v ∈ X := by
    simpa [MGraph.edgesIn] using he
  exact ⟨fun _ => hall w hw, fun _ => hall u hu⟩

-- proof of `afdColour_eq_X` by claude-haiku (fallback, compile round 1)
/-- If `M` meets every component, the only colour class is `X`.
Proof: `afdColour_mem_iff`; `C ⊆ X`; for `v ∈ X` take `w ∈ M` reachable from
`v` in `J[X]` (`hM`); `MGraph.mp_ec_reach` gives `v ∈ C ↔ w ∈ C`, and
`w ∈ M ⊆ C`; `Finset.Subset.antisymm`. -/
theorem afdColour_eq_X (J : Graph) {X M C : Finset (Fin J.n)} (hM : J.toM.MeetsAllComps X M)
    (hC : C ∈ afdColourSet J X M) : C = X := by
  obtain ⟨hMC, hCX, hEC⟩ := (afdColour_mem_iff J X M C).1 hC
  unfold MGraph.MeetsAllComps at hM
  apply Finset.Subset.antisymm hCX
  intro v hv
  obtain ⟨w, hwM, hr⟩ := hM v hv
  exact (J.toM.mp_ec_reach hEC hr).mpr (hMC hwM)

-- proof of `afdColour_card_one` by claude-haiku (fallback, compile round 1)
/-- Proof: `Finset.card_eq_one`, use `X`: `X ∈ afdColourSet` (`afdColour_mem_iff`,
`hMX`, `afdEdgeClosed_self`) and `afdColour_eq_X`
(`Finset.eq_singleton_iff_unique_mem`). -/
theorem afdColour_card_one (J : Graph) {X M : Finset (Fin J.n)} (hMX : M ⊆ X)
    (hM : J.toM.MeetsAllComps X M) : (afdColourSet J X M).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨X, ?_⟩
  ext C
  rw [Finset.mem_singleton]
  constructor
  · intro hC
    exact afdColour_eq_X J hM hC
  · intro hC
    rw [hC]
    exact (afdColour_mem_iff J X M X).2 ⟨hMX, subset_refl X, afdEdgeClosed_self J X⟩

-- proof of `afdColour_card_zero` by claude-haiku (fallback, compile round 1)
/-- Proof: `Finset.card_eq_zero`, `Finset.eq_empty_iff_forall_notMem`; a
member `C` would give `M ⊆ C ⊆ X` (`afdColour_mem_iff`). -/
theorem afdColour_card_zero (J : Graph) {X M : Finset (Fin J.n)} (hMX : ¬ M ⊆ X) :
    (afdColourSet J X M).card = 0 := by
  rw [Finset.card_eq_zero]
  ext C
  constructor
  · intro hC
    have hh := (afdColour_mem_iff J X M C).1 hC
    exact absurd (hh.1.trans hh.2.1) hMX
  · intro hC
    first
      | exact absurd hC (Finset.notMem_empty C)
      | exact absurd hC (Finset.not_mem_empty C)
      | simp at hC

-- proof of `afdColour_K_exists` by claude-haiku (fallback, compile round 1)
/-- A component of `J[X]` without a marker.
Proof: as in `markers_parity`: unfold `MGraph.MeetsAllComps`, `push_neg` gives
`v ∈ X` reaching no marker; take `K = J.toM.compVerts X v`
(`MGraph.mp_mem_compVerts`, `MGraph.mp_ec_compVerts`,
`SimpleGraph.Reachable.refl`). -/
theorem afdColour_K_exists (J : Graph) {X M : Finset (Fin J.n)}
    (hM : ¬ J.toM.MeetsAllComps X M) :
    ∃ K : Finset (Fin J.n), K ⊆ X ∧ (∀ w ∈ M, w ∉ K) ∧ K.Nonempty ∧ J.toM.EdgeClosed X K := by
  unfold MGraph.MeetsAllComps at hM
  push_neg at hM
  obtain ⟨v, hvX, hv⟩ := hM
  refine ⟨J.toM.compVerts X v, ?_, ?_, ?_, J.toM.mp_ec_compVerts X v⟩
  · intro w hw
    exact (J.toM.mp_mem_compVerts.1 hw).1
  · intro w hw hwK
    exact hv w hw (J.toM.mp_mem_compVerts.1 hwK).2
  · exact ⟨v, J.toM.mp_mem_compVerts.2 ⟨hvX, SimpleGraph.Reachable.refl _⟩⟩

-- proof of `afdEven_of_involution` by claude-haiku (fallback, compile round 1)
/-- A finite set with a fixed-point-free involution has even size.
Proof: `MGraph.mp_parity_aux S ∅ (fun _ => False)` (the filter by `False` is
empty) with `g`, then `Finset.card_empty`. Or directly with
`Finset.sum_involution` in `ZMod 2`. -/
theorem afdEven_of_involution {α : Type*} [DecidableEq α] (S : Finset α) (g : α → α)
    (hmem : ∀ a ∈ S, g a ∈ S) (hne : ∀ a ∈ S, g a ≠ a) (hinv : ∀ a ∈ S, g (g a) = a) :
    S.card % 2 = 0 := by
  have hE : Even S.card := by
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_involution (fun a _ => g a)
      (fun _ _ => show (1 : ZMod 2) + 1 = 0 from by decide) ?_ ?_ ?_
    · intro a ha _
      exact hne a ha
    · intro a ha
      exact hmem a ha
    · intro a ha
      exact hinv a ha
  exact Nat.even_iff.1 hE

-- proof of `afdColour_even` by claude-haiku (fallback, compile round 1)
/-- If some component has no marker, the number of colour classes is even.
Proof: `afdColour_K_exists` gives `K`; `afdEven_of_involution` with
`g C = symmDiff C K`: membership by `afdColour_mem_iff`, `Finset.mem_symmDiff`
(`M ⊆ C`, `M ∩ K = ∅`, `C, K ⊆ X`) and `MGraph.mp_ec_symmDiff`; `g C ≠ C`
since `K` is nonempty (`symmDiff_eq_left`); `symmDiff_symmDiff_cancel_right`. -/
theorem afdColour_even (J : Graph) {X M : Finset (Fin J.n)} (hM : ¬ J.toM.MeetsAllComps X M) :
    (afdColourSet J X M).card % 2 = 0 := by
  obtain ⟨K, hKX, hMK, ⟨k, hk⟩, hKe⟩ := afdColour_K_exists J hM
  refine afdEven_of_involution _ (fun C => symmDiff C K) ?_ ?_ ?_
  · intro C hC
    show symmDiff C K ∈ afdColourSet J X M
    obtain ⟨hMC, hCX, hCe⟩ := (afdColour_mem_iff J X M C).1 hC
    rw [afdColour_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have h1 := hMC hw
      have h2 := hMK w hw
      rw [Finset.mem_symmDiff]
      tauto
    · intro w hw
      rw [Finset.mem_symmDiff] at hw
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hCX h1
      · exact hKX h1
    · intro e he u hu w hw
      have h1 := hCe e he u hu w hw
      have h2 := hKe e he u hu w hw
      simp only [Finset.mem_symmDiff]
      tauto
  · intro C _ heq
    have heq' : symmDiff C K = C := heq
    have h : k ∈ symmDiff C K ↔ k ∈ C := by rw [heq']
    rw [Finset.mem_symmDiff] at h
    tauto
  · intro C _
    first
      | exact symmDiff_symmDiff_cancel_right C K
      | (ext w; simp only [Finset.mem_symmDiff]; tauto)

-- proof of `afdColour_parity` by claude-haiku (fallback, compile round 1)
/-- Parity of the number of colour classes.
Proof: `by_cases hMX : M ⊆ X`, `by_cases hM : MeetsAllComps`;
`afdColour_card_one`, `afdColour_even`, `afdColour_card_zero`; `omega`/`simp`. -/
theorem afdColour_parity (J : Graph) (X M : Finset (Fin J.n)) :
    (afdColourSet J X M).card % 2 = 1 ↔ M ⊆ X ∧ J.toM.MeetsAllComps X M := by
  constructor
  · intro h
    by_contra hn
    by_cases hMX : M ⊆ X
    · have hM : ¬ J.toM.MeetsAllComps X M := fun hm => hn ⟨hMX, hm⟩
      have := afdColour_even J hM
      omega
    · have := afdColour_card_zero J hMX
      omega
  · rintro ⟨hMX, hM⟩
    simp [afdColour_card_one J hMX hM]

/-! ## Satisfying assignments with fixed `s` and `μ` -/

open Classical in
/-- The colour class of an assignment. -/
noncomputable def afdCSet (J : Graph) (β : ℕ → Bool) : Finset (Fin J.n) :=
  univ.filter (fun v => β (2 * J.n + v) = true)

-- proof of `afdSat_y` by claude-haiku (fallback, compile round 1)
/-- Edge variables are determined: `y_e = [e ∈ E(J[X])]`.
Proof: `afdEdgeCl_sat_iff` gives `y_e = s_{p₁} && s_{p₂}`; rewrite with `hS`
and `afdMem_edgesIn_iff`; `Bool.decide_and`. -/
theorem afdSat_y (J : Graph) {X : Finset (Fin J.n)} {β : ℕ → Bool}
    (hS : ∀ v : Fin J.n, β v = decide (v ∈ X)) (hE : CNF.Sat β (afdEdgeCl J)) :
    ∀ e : Fin J.m, β (3 * J.n + e) = decide (e ∈ J.toM.edgesIn X) := by
  intro e
  obtain ⟨h1, _⟩ := (afdEdgeCl_sat_iff J β).1 hE e
  rw [h1, hS, hS]
  first
    | simp only [afdMem_edgesIn_iff, Bool.decide_and]
    | simp [afdMem_edgesIn_iff]

-- proof of `afdSat_colour` by claude-haiku (fallback, compile round 1)
/-- The colour class of a satisfying assignment is allowed.
Proof: `afdColour_mem_iff`, `afdCSet`, `Finset.mem_filter`.
`M ⊆ C`: `μ_v → c_v` (`afdVertCl_sat_iff`, `hM`). `C ⊆ X`: `c_v → s_v` (`hS`).
Edge-closed: `afdEdgeClosed_iff`; for `e ∈ E(J[X])`, `y_e` is true
(`afdSat_y`), so `c_{p₁} = c_{p₂}` (`afdEdgeCl_sat_iff`). -/
theorem afdSat_colour (J : Graph) {X M : Finset (Fin J.n)} {β : ℕ → Bool}
    (hS : ∀ v : Fin J.n, β v = decide (v ∈ X)) (hM : ∀ v : Fin J.n, β (J.n + v) = decide (v ∈ M))
    (hV : CNF.Sat β (afdVertCl J)) (hE : CNF.Sat β (afdEdgeCl J)) :
    afdCSet J β ∈ afdColourSet J X M := by
  rw [afdColour_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hb : β (J.n + v) = true := by
      rw [hM v]
      exact decide_eq_true hv
    have hc : β (2 * J.n + v) = true := ((afdVertCl_sat_iff J β).1 hV v).2.2 hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
  · intro v hv
    unfold afdCSet at hv
    have hc := (Finset.mem_filter.1 hv).2
    have h1 : β v = true := ((afdVertCl_sat_iff J β).1 hV v).2.1 hc
    rw [hS v] at h1
    exact of_decide_eq_true h1
  · rw [afdEdgeClosed_iff]
    intro e he
    have hy : β (3 * J.n + e) = true := by
      rw [afdSat_y J hS hE e]
      exact decide_eq_true he
    have h2 := ((afdEdgeCl_sat_iff J β).1 hE e).2 hy
    first
      | simp only [afdCSet, Finset.mem_filter, Finset.mem_univ, true_and, h2]
      | (unfold afdCSet; simp [h2])

-- proof of `afdAgree_N0` by claude-haiku (fallback, compile round 1)
/-- Agreement on `s, μ, c` (below `3n`) gives agreement on `y` (below `N₀`).
Proof: `intro i hi`; if `i < 3n` use `h3`; otherwise `i = 3n + e` with
`e < m`; by `afdEdgeCl_sat_iff` on both sides `y_e = s_{p₁} && s_{p₂}`, and
the `s` values agree (`h3`, `p.i < n ≤ 3n`). -/
theorem afdAgree_N0 (J : Graph) {β β' : ℕ → Bool} (hE : CNF.Sat β (afdEdgeCl J))
    (hE' : CNF.Sat β' (afdEdgeCl J)) (h3 : ∀ i < 3 * J.n, β i = β' i) :
    ∀ i < afdN0 J, β i = β' i := by
  intro i hi
  by_cases hi3 : i < 3 * J.n
  · exact h3 i hi3
  · unfold afdN0 at hi
    have hm : i - 3 * J.n < J.m := by omega
    obtain ⟨e, he⟩ : ∃ e : Fin J.m, (e : ℕ) = i - 3 * J.n := ⟨⟨i - 3 * J.n, hm⟩, rfl⟩
    have hid : 3 * J.n + (e : ℕ) = i := by omega
    have ha := ((afdEdgeCl_sat_iff J β).1 hE e).1
    have hb := ((afdEdgeCl_sat_iff J β').1 hE' e).1
    rw [hid] at ha hb
    have hp1 : β (Quot.out (J.ends e)).1 = β' (Quot.out (J.ends e)).1 :=
      h3 _ (by have := (Quot.out (J.ends e)).1.isLt; omega)
    have hp2 : β (Quot.out (J.ends e)).2 = β' (Quot.out (J.ends e)).2 :=
      h3 _ (by have := (Quot.out (J.ends e)).2.isLt; omega)
    rw [ha, hb, hp1, hp2]

-- proof of `afdLt3n` by claude-haiku (fallback, compile round 1)
/-- Agreement below `3n` from agreement on the three blocks.
Proof: `intro i hi`; cases `i < n` (`v = ⟨i, _⟩`), `i < 2n` (`v = ⟨i - n, _⟩`,
`i = n + v`), else `v = ⟨i - 2n, _⟩`, `i = 2n + v`; `omega`. -/
theorem afdLt3n (J : Graph) {f g : ℕ → Bool}
    (h : ∀ v : Fin J.n, f v = g v ∧ f (J.n + v) = g (J.n + v) ∧ f (2 * J.n + v) = g (2 * J.n + v)) :
    ∀ i < 3 * J.n, f i = g i := by
  intro i hi
  by_cases h1 : i < J.n
  · exact (h ⟨i, h1⟩).1
  · by_cases h2 : i < 2 * J.n
    · have b := (h ⟨i - J.n, by omega⟩).2.1
      simp only [Fin.val_mk, show J.n + (i - J.n) = i from by omega] at b
      exact b
    · have c := (h ⟨i - 2 * J.n, by omega⟩).2.2
      simp only [Fin.val_mk, show 2 * J.n + (i - 2 * J.n) = i from by omega] at c
      exact c

/-! ## Building a satisfying assignment from a colour class -/

/-- The assignment of `s, μ, c, y` for `(X, M, C)` (false elsewhere). -/
noncomputable def afdAssign (J : Graph) (X M C : Finset (Fin J.n)) : ℕ → Bool := fun i =>
  if h : i < J.n then decide ((⟨i, h⟩ : Fin J.n) ∈ X)
  else if h2 : i < 2 * J.n then decide ((⟨i - J.n, by omega⟩ : Fin J.n) ∈ M)
  else if h3 : i < 3 * J.n then decide ((⟨i - 2 * J.n, by omega⟩ : Fin J.n) ∈ C)
  else if h4 : i < 3 * J.n + J.m then
    decide ((⟨i - 3 * J.n, by omega⟩ : Fin J.m) ∈ J.toM.edgesIn X)
  else false

-- proof of `afdAssign_s` by claude-haiku (fallback, compile round 1)
/-- Proof: `unfold afdAssign`, `dif_pos v.isLt`. -/
theorem afdAssign_s (J : Graph) (X M C : Finset (Fin J.n)) (v : Fin J.n) :
    afdAssign J X M C v = decide (v ∈ X) := by
  simp [afdAssign, v.isLt]

-- proof of `afdAssign_mu` by claude-haiku (fallback, compile round 1)
/-- Proof: `unfold afdAssign`, `dif_neg`, `dif_pos` (`omega`); the index is
`v` (`Fin.ext`, `Nat.add_sub_cancel_left`). -/
theorem afdAssign_mu (J : Graph) (X M C : Finset (Fin J.n)) (v : Fin J.n) :
    afdAssign J X M C (J.n + v) = decide (v ∈ M) := by
  have hv := v.isLt
  have h1 : ¬ (J.n + (v : ℕ) < J.n) := by omega
  have h2 : J.n + (v : ℕ) < 2 * J.n := by omega
  simp [afdAssign, h1, h2]

-- proof of `afdAssign_c` by claude-haiku (fallback, compile round 1)
/-- Proof: `unfold afdAssign`, `dif_neg` twice, `dif_pos` (`omega`); the index
is `v` (`Fin.ext`, `omega`). -/
theorem afdAssign_c (J : Graph) (X M C : Finset (Fin J.n)) (v : Fin J.n) :
    afdAssign J X M C (2 * J.n + v) = decide (v ∈ C) := by
  have hv := v.isLt
  have h1 : ¬ (2 * J.n + (v : ℕ) < J.n) := by omega
  have h2 : ¬ (2 * J.n + (v : ℕ) < 2 * J.n) := by omega
  have h3 : 2 * J.n + (v : ℕ) < 3 * J.n := by omega
  simp [afdAssign, h1, h2, h3]

-- proof of `afdAssign_y` by claude-haiku (fallback, compile round 1)
/-- Proof: `unfold afdAssign`, `dif_neg` three times, `dif_pos` (`omega`); the
index is `e` (`Fin.ext`, `omega`). -/
theorem afdAssign_y (J : Graph) (X M C : Finset (Fin J.n)) (e : Fin J.m) :
    afdAssign J X M C (3 * J.n + e) = decide (e ∈ J.toM.edgesIn X) := by
  have he := e.isLt
  have h1 : ¬ (3 * J.n + (e : ℕ) < J.n) := by omega
  have h2 : ¬ (3 * J.n + (e : ℕ) < 2 * J.n) := by omega
  have h3 : ¬ (3 * J.n + (e : ℕ) < 3 * J.n) := by omega
  have h4 : 3 * J.n + (e : ℕ) < 3 * J.n + J.m := by omega
  simp [afdAssign, h1, h2, h3, h4]

-- proof of `afdAssign_vert` by claude-haiku (fallback, compile round 1)
/-- Vertex clauses hold.
Proof: `afdVertCl_sat_iff`; `afdAssign_s`, `afdAssign_mu`, `afdAssign_c`;
`afdColour_mem_iff` gives `M ⊆ C ⊆ X`; `decide_eq_true_eq`. -/
theorem afdAssign_vert (J : Graph) {X M C : Finset (Fin J.n)} (hC : C ∈ afdColourSet J X M) :
    CNF.Sat (afdAssign J X M C) (afdVertCl J) := by
  rw [afdVertCl_sat_iff]
  rw [afdColour_mem_iff] at hC
  obtain ⟨hMC, hCX, -⟩ := hC
  intro v
  simp only [afdAssign_mu, afdAssign_s, afdAssign_c, decide_eq_true_eq]
  exact ⟨fun h => hCX (hMC h), fun h => hCX h, fun h => hMC h⟩

-- proof of `afdAssign_edge` by claude-haiku (fallback, compile round 1)
/-- Edge clauses hold.
Proof: `afdEdgeCl_sat_iff`; `afdAssign_y`, `afdAssign_s`, `afdAssign_c`;
`afdMem_edgesIn_iff` (`Bool.decide_and`); for `e ∈ E(J[X])`,
`afdEdgeClosed_iff` (from `afdColour_mem_iff`) gives `p₁ ∈ C ↔ p₂ ∈ C`
(`Bool.decide_congr`/`decide_eq_decide`). -/
theorem afdAssign_edge (J : Graph) {X M C : Finset (Fin J.n)} (hC : C ∈ afdColourSet J X M) :
    CNF.Sat (afdAssign J X M C) (afdEdgeCl J) := by
  rw [afdEdgeCl_sat_iff]
  rw [afdColour_mem_iff] at hC
  obtain ⟨-, -, hcl⟩ := hC
  rw [afdEdgeClosed_iff] at hcl
  intro e
  simp only [afdAssign_y, afdAssign_s, afdAssign_c]
  by_cases he : e ∈ J.toM.edgesIn X
  · have hp := (afdMem_edgesIn_iff J X e).1 he
    have hc := hcl e he
    simp [he, hp.1, hp.2, hc]
  · have hn : ¬ ((Quot.out (J.ends e)).1 ∈ X ∧ (Quot.out (J.ends e)).2 ∈ X) :=
      fun h => he ((afdMem_edgesIn_iff J X e).2 h)
    rw [decide_eq_false he, ← Bool.decide_and, decide_eq_false hn]
    exact ⟨rfl, by simp⟩

-- proof of `afdAssign_q` by claude-haiku (fallback, compile round 1)
/-- `Q` clauses hold.
Proof: `afdQCl_sat_iff`, `afdAssign_s`, `decide_eq_false_iff_not`. -/
theorem afdAssign_q (J : Graph) (Q : List (Finset (Fin J.n))) {X M C : Finset (Fin J.n)}
    (hq : ∀ q ∈ Q, ∃ v ∈ q, v ∉ X) : CNF.Sat (afdAssign J X M C) (afdQCl J Q) := by
  rw [afdQCl_sat_iff]
  intro q hqQ
  obtain ⟨v, hv, hvX⟩ := hq q hqQ
  exact ⟨v, hv, by rw [afdAssign_s]; exact decide_eq_false hvX⟩

/-! ## Splitting the count by `(s, μ)` -/

open Classical in
/-- The values of `s` and `μ` of an assignment, as sets. -/
noncomputable def afdKey (J : Graph) {N : ℕ} (α : Fin N → Bool) :
    Finset (Fin J.n) × Finset (Fin J.n) :=
  (univ.filter (fun v => CNF.extend α v.val = true),
    univ.filter (fun v => CNF.extend α (J.n + v.val) = true))

theorem afdKey_iff_bool (b : Bool) (P : Prop) [Decidable P] (h : b = true ↔ P) :
    b = decide P := by
  by_cases hp : P <;> cases b <;> simp_all

-- proof of `afdKey_iff` by claude-haiku (fallback, compile round 2)
/-- Proof: `afdKey`, `Prod.ext_iff`, `Finset.ext_iff`, `Finset.mem_filter`;
`Graph.sLit`, `Graph.muLit`; a Boolean `b` satisfies `(b = true ↔ P) ↔ b = decide P`
(`Bool.eq_iff_iff`/cases on `b`); `forall_and`. -/
theorem afdKey_iff (J : Graph) {N : ℕ} (α : Fin N → Bool) (X M : Finset (Fin J.n)) :
    afdKey J α = (X, M) ↔ ∀ v : Fin J.n, CNF.extend α (J.sLit v).var = decide (v ∈ X) ∧
      CNF.extend α (J.muLit v).var = decide (v ∈ M) := by
  unfold afdKey
  constructor
  · intro h v
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    have e1 := (Finset.ext_iff.mp h1) v
    have e2 := (Finset.ext_iff.mp h2) v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at e1 e2
    simp only [Graph.sLit, Graph.muLit]
    exact ⟨afdKey_iff_bool _ _ e1, afdKey_iff_bool _ _ e2⟩
  · intro h
    refine Prod.ext (Finset.ext fun v => ?_) (Finset.ext fun v => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : CNF.extend α v.val = decide (v ∈ X) := (h v).1
      rw [h1, decide_eq_true_iff]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : CNF.extend α (J.n + v.val) = decide (v ∈ M) := (h v).2
      rw [h2, decide_eq_true_iff]

/-! ## The values of the forms -/

theorem afdSum_toNat {n : ℕ} (f : ℕ → Bool) (off : ℕ) (X : Finset (Fin n))
    (h : ∀ v : Fin n, f (off + v) = decide (v ∈ X)) :
    ∑ i ∈ range n, (f (off + i)).toNat = X.card := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (f (off + i)).toNat) n]
  simp only [h]
  simp [Bool.toNat, Finset.sum_boole]

theorem afdSum_w {n : ℕ} (f : ℕ → Bool) (off : ℕ) (X : Finset (Fin n))
    (h : ∀ v : Fin n, f (off + v) = decide (v ∈ X)) (w : Fin n → ℕ) :
    ∑ i : Fin n, w i * (f (off + i)).toNat = ∑ v ∈ X, w v := by
  simp only [h]
  simp [Bool.toNat, Finset.sum_ite_mem]

/-- The values of the three forms on a satisfying assignment with
`s = [· ∈ X]`, `μ = [· ∈ M]`: `|X|`, `|M| + |E(J[X])|`, `w(X, M)`. -/
theorem afdForms_val (J : Graph) (ws wm : Fin J.n → ℕ) {X M : Finset (Fin J.n)}
    {α : Fin (afdVars J) → Bool}
    (hS : ∀ v : Fin J.n, CNF.extend α v = decide (v ∈ X))
    (hM : ∀ v : Fin J.n, CNF.extend α (J.n + v) = decide (v ∈ M))
    (hE : CNF.Sat (CNF.extend α) (afdEdgeCl J)) :
    (afdForms J ws wm).map (fun a => linVal (afdVars J) a α) =
      [X.card, M.card + (J.toM.edgesIn X).card, J.afdWeight ws wm X M] := by
  have hY := afdSat_y J hS hE
  simp only [afdForms, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [afdLinVal_eq _ (by simp [afdVars]; omega), afdLv_replicate, one_mul]
    exact afdSum_toNat _ 0 X (fun v => by rw [zero_add]; exact hS v)
  · rw [afdLinVal_eq _ (by simp [afdVars]; omega)]
    simp only [afdLv_append, afdLv_replicate, List.length_append, List.length_replicate,
      zero_mul, one_mul, zero_add, add_zero]
    rw [afdSum_toNat (CNF.extend α) _ M ?h1, afdSum_toNat (CNF.extend α) _ (J.toM.edgesIn X) ?h2]
    case h1 => intro v; convert hM v using 2
    case h2 => intro e; convert hY e using 2; omega
  · rw [afdLinVal_eq _ (by simp [afdVars]; omega)]
    simp only [afdLv_append, afdLv_ofFn, List.length_ofFn]
    rw [afdSum_w (CNF.extend α) 0 X (fun v => by rw [zero_add]; exact hS v),
      afdSum_w (CNF.extend α) (0 + J.n) M (fun v => by rw [zero_add]; exact hM v)]
    rfl

/-! ## Sums over the bins -/

open Classical in
/-- A sum of numbers `N_{(a, a+j, t)}` over `a ∈ s` counts the satisfying
assignments whose values are `(a, a+j, t)` for some `a ∈ s`. -/
theorem afdSum_bins (N : ℕ) (Γ : Constraints) (forms : List (List ℕ)) (s : Finset ℕ)
    (j t : ℕ) :
    ∑ a ∈ s, numV N Γ forms [a, a + j, t] =
      (univ.filter (fun α : Fin N → Bool => Γ.Sat (CNF.extend α) ∧
        ∃ a ∈ s, forms.map (fun f => linVal N f α) = [a, a + j, t])).card := by
  unfold numV
  rw [← Finset.card_biUnion]
  · congr 1
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      exact ⟨h1, a, ha, h2⟩
    · rintro ⟨h1, a, ha, h2⟩
      exact ⟨a, ha, h1, h2⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have h := h1.2.2.symm.trans h2.2.2
    simp only [List.cons.injEq] at h
    exact hab h.1

theorem afdCard_le {n : ℕ} (X : Finset (Fin n)) : X.card ≤ n := by
  simpa using Finset.card_le_univ X

/-- `(X, M)` lies in one of the bins. -/
def afdBin (J : Graph) (k' j : ℕ) (ws wm : Fin J.n → ℕ) (t : ℕ) (X M : Finset (Fin J.n)) :
    Prop :=
  J.n - k' ≤ X.card ∧ M.card + (J.toM.edgesIn X).card = X.card + j ∧ J.afdWeight ws wm X M = t

theorem afdBin_iff_vals (x y z n k' j t : ℕ) (hx : x ≤ n) :
    (∃ a ∈ Icc (n - k') n, [x, y, z] = [a, a + j, t]) ↔ (n - k' ≤ x ∧ y = x + j ∧ z = t) := by
  constructor
  · rintro ⟨a, ha, h⟩
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(Finset.mem_Icc.1 ha).1, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x, Finset.mem_Icc.2 ⟨h1, hx⟩, by simp [h2, h3]⟩

/-! ## Restricting by `afdFix` -/

theorem afdFix_eval (J : Graph) (X M : Finset (Fin J.n)) (β : ℕ → Bool) :
    (∀ l ∈ afdFix J X M, l.eval β = true) ↔
      ∀ v : Fin J.n, β v = decide (v ∈ X) ∧ β (J.n + v) = decide (v ∈ M) := by
  have key : ∀ v : Fin J.n,
      (((if v ∈ X then J.sLit v else (J.sLit v).neg).eval β = true) ↔ β v = decide (v ∈ X)) ∧
      (((if v ∈ M then J.muLit v else (J.muLit v).neg).eval β = true) ↔
        β (J.n + v) = decide (v ∈ M)) := by
    intro v
    constructor <;> split_ifs with h <;> simp [h, Lit.eval, Lit.neg, Graph.sLit, Graph.muLit]
  unfold afdFix
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro h v
    exact ⟨(key v).1.1 (h _ ⟨v, Or.inl rfl⟩), (key v).2.1 (h _ ⟨v, Or.inr rfl⟩)⟩
  · rintro h l ⟨v, rfl | rfl⟩
    · exact (key v).1.2 (h v).1
    · exact (key v).2.2 (h v).2

/-- The values of the forms, from the key and `Sat`. -/
theorem afdVals_of (J : Graph) (Q : List (Finset (Fin J.n))) (ws wm : Fin J.n → ℕ)
    {X M : Finset (Fin J.n)} {α : Fin (afdVars J) → Bool} (hk : afdKey J α = (X, M))
    (hs : (afdGamma J Q).Sat (CNF.extend α)) :
    (afdForms J ws wm).map (fun a => linVal (afdVars J) a α) =
      [X.card, M.card + (J.toM.edgesIn X).card, J.afdWeight ws wm X M] :=
  afdForms_val J ws wm (fun v => ((afdKey_iff J α X M).1 hk v).1)
    (fun v => ((afdKey_iff J α X M).1 hk v).2) ((afdGamma_sat_iff J Q _).1 hs).2.1

open Classical in
/-- The satisfying assignments with key `(X, M)`. -/
noncomputable def afdCnt (J : Graph) (Q : List (Finset (Fin J.n))) (X M : Finset (Fin J.n)) : ℕ :=
  (univ.filter (fun α : Fin (afdVars J) → Bool =>
    afdKey J α = (X, M) ∧ (afdGamma J Q).Sat (CNF.extend α))).card

open Classical in
/-- The satisfying assignments with key `p`, if `p` is in a bin. -/
noncomputable def afdT (J : Graph) (Q : List (Finset (Fin J.n))) (k' j : ℕ)
    (ws wm : Fin J.n → ℕ) (t : ℕ) (p : Finset (Fin J.n) × Finset (Fin J.n)) : ℕ :=
  (univ.filter (fun α : Fin (afdVars J) → Bool =>
    afdKey J α = p ∧ (afdGamma J Q).Sat (CNF.extend α) ∧ afdBin J k' j ws wm t p.1 p.2)).card

open Classical in
theorem afdT_eq (J : Graph) (Q : List (Finset (Fin J.n))) (k' j : ℕ)
    (ws wm : Fin J.n → ℕ) (t : ℕ) (X M : Finset (Fin J.n)) :
    afdT J Q k' j ws wm t (X, M) = if afdBin J k' j ws wm t X M then afdCnt J Q X M else 0 := by
  unfold afdT afdCnt
  split_ifs with hb
  · congr 1
    apply Finset.filter_congr
    intro α _
    simp [hb]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α _ h
    exact hb h.2.2

/-- The restricted sum is `afdT`. -/
theorem afdS_eq (J : Graph) (Q : List (Finset (Fin J.n))) (k' : ℕ) (ws wm : Fin J.n → ℕ)
    (j t : ℕ) (X M : Finset (Fin J.n)) :
    ∑ a ∈ Icc (J.n - k') J.n,
        numV (afdVars J) ((afdGamma J Q).addUnits (afdFix J X M)) (afdForms J ws wm)
          [a, a + j, t] = afdT J Q k' j ws wm t (X, M) := by
  classical
  rw [afdSum_bins]
  unfold afdT
  congr 1
  apply Finset.filter_congr
  intro α _
  rw [cons_sat_addUnits, afdFix_eval]
  constructor
  · rintro ⟨⟨hs, hfix⟩, hex⟩
    have hk : afdKey J α = (X, M) := (afdKey_iff J α X M).2 (fun v => hfix v)
    rw [afdVals_of J Q ws wm hk hs, afdBin_iff_vals _ _ _ _ _ _ _ (afdCard_le X)] at hex
    exact ⟨hk, hs, hex⟩
  · rintro ⟨hk, hs, hb⟩
    refine ⟨⟨hs, fun v => (afdKey_iff J α X M).1 hk v⟩, ?_⟩
    rw [afdVals_of J Q ws wm hk hs, afdBin_iff_vals _ _ _ _ _ _ _ (afdCard_le X)]
    exact hb

/-- The unrestricted sum splits by the key. -/
theorem afdTotal_eq (J : Graph) (Q : List (Finset (Fin J.n))) (k' : ℕ) (ws wm : Fin J.n → ℕ)
    (j t : ℕ) :
    ∑ a ∈ Icc (J.n - k') J.n, numV (afdVars J) (afdGamma J Q) (afdForms J ws wm) [a, a + j, t] =
      ∑ p, afdT J Q k' j ws wm t p := by
  classical
  rw [afdSum_bins, Finset.card_eq_sum_card_fiberwise (f := afdKey J) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  obtain ⟨X, M⟩ := p
  unfold afdT
  congr 1
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hs, hex⟩, hk⟩
    rw [afdVals_of J Q ws wm hk hs, afdBin_iff_vals _ _ _ _ _ _ _ (afdCard_le X)] at hex
    exact ⟨hk, hs, hex⟩
  · rintro ⟨hk, hs, hb⟩
    refine ⟨⟨hs, ?_⟩, hk⟩
    rw [afdVals_of J Q ws wm hk hs, afdBin_iff_vals _ _ _ _ _ _ _ (afdCard_le X)]
    exact hb

/-! ## The count with a fixed key -/

theorem afdExtend_lt {N : ℕ} (α : Fin N → Bool) {i : ℕ} (h : i < N) :
    CNF.extend α i = α ⟨i, h⟩ := by
  unfold CNF.extend
  rw [dif_pos h]

/-- The VarsLt part of the size bound. -/
theorem afdGamma_varsLt (J : Graph) (Q : List (Finset (Fin J.n))) :
    (afdGamma J Q).VarsLt (afdVars J) := by
  refine ⟨?_, by simp [afdGamma_amo]⟩
  rw [afdGamma_cls]
  exact (varsLt_append _ _ _).2 ⟨(varsLt_append _ _ _).2 ⟨afdVertCl_varsLt J,
    afdEdgeCl_varsLt J⟩, afdQCl_varsLt J Q⟩

open Classical in
theorem afdCnt_eq (J : Graph) (Q : List (Finset (Fin J.n))) (X M : Finset (Fin J.n)) :
    afdCnt J Q X M =
      if (∀ q ∈ Q, ∃ v ∈ q, v ∉ X) then (afdColourSet J X M).card else 0 := by
  unfold afdCnt
  split_ifs with hq
  · refine Finset.card_nbij (fun α => afdCSet J (CNF.extend α)) ?_ ?_ ?_
    · intro α hα
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα
      obtain ⟨hk, hs⟩ := hα
      have hP := (afdKey_iff J α X M).1 hk
      obtain ⟨hV, hE, -⟩ := (afdGamma_sat_iff J Q _).1 hs
      exact Finset.mem_coe.2 (afdSat_colour J (fun v => (hP v).1) (fun v => (hP v).2) hV hE)
    · intro α hα α' hα' hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα hα'
      have hP := (afdKey_iff J α X M).1 hα.1
      have hP' := (afdKey_iff J α' X M).1 hα'.1
      have hE := ((afdGamma_sat_iff J Q _).1 hα.2).2.1
      have hE' := ((afdGamma_sat_iff J Q _).1 hα'.2).2.1
      have hc' : afdCSet J (CNF.extend α) = afdCSet J (CNF.extend α') := hc
      have hcv : ∀ v : Fin J.n,
          CNF.extend α (2 * J.n + (v : ℕ)) = CNF.extend α' (2 * J.n + (v : ℕ)) := by
        intro v
        have h1 : v ∈ afdCSet J (CNF.extend α) ↔ CNF.extend α (2 * J.n + (v : ℕ)) = true := by
          unfold afdCSet; simp
        have h2 : v ∈ afdCSet J (CNF.extend α') ↔ CNF.extend α' (2 * J.n + (v : ℕ)) = true := by
          unfold afdCSet; simp
        exact Bool.eq_iff_iff.mpr (by rw [← h1, ← h2, hc'])
      have h3 : ∀ i < 3 * J.n, CNF.extend α i = CNF.extend α' i :=
        afdLt3n J (fun v => ⟨((hP v).1).trans ((hP' v).1).symm,
          ((hP v).2).trans ((hP' v).2).symm, hcv v⟩)
      exact afdFin_ext_of_extend (afdAgree_N0 J hE hE' h3)
    · intro C hC
      have hC' : C ∈ afdColourSet J X M := Finset.mem_coe.1 hC
      let α : Fin (afdVars J) → Bool := fun k => afdAssign J X M C k.val
      have hag : ∀ i < afdVars J, CNF.extend α i = afdAssign J X M C i :=
        fun i hi => afdExtend_lt α hi
      refine ⟨α, ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨(afdKey_iff J α X M).2 (fun v => ⟨?_, ?_⟩), ?_⟩
        · exact (hag v (by unfold afdVars; have := v.isLt; omega)).trans (afdAssign_s J X M C v)
        · exact (hag (J.n + v) (by unfold afdVars; have := v.isLt; omega)).trans
            (afdAssign_mu J X M C v)
        · rw [cons_sat_congr hag (afdGamma_varsLt J Q), afdGamma_sat_iff]
          exact ⟨afdAssign_vert J hC', afdAssign_edge J hC', afdAssign_q J Q hq⟩
      · ext v
        show v ∈ afdCSet J (CNF.extend α) ↔ v ∈ C
        unfold afdCSet
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hag _ (by unfold afdVars; have := v.isLt; omega), afdAssign_c]
        simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro α - ⟨hk, hs⟩
    apply hq
    intro q hqQ
    have hP := (afdKey_iff J α X M).1 hk
    obtain ⟨v, hv, hb⟩ := (afdQCl_sat_iff J Q _).1 ((afdGamma_sat_iff J Q _).1 hs).2.2 q hqQ
    refine ⟨v, hv, ?_⟩
    have h1 : CNF.extend α v = decide (v ∈ X) := (hP v).1
    rw [h1] at hb
    simpa using hb

/-- Parity of `afdT`. -/
theorem afdT_odd (J : Graph) (Q : List (Finset (Fin J.n))) (k' j : ℕ)
    (ws wm : Fin J.n → ℕ) (t : ℕ) (X M : Finset (Fin J.n)) :
    afdT J Q k' j ws wm t (X, M) % 2 = 1 ↔ (J.InFj Q k' j X M ∧ J.afdWeight ws wm X M = t) := by
  classical
  rw [afdT_eq, afdCnt_eq]
  have hc := afdCard_compl J X
  unfold Graph.InFj Graph.AfdAdmissible
  split_ifs with hb hq
  · rw [afdColour_parity]
    obtain ⟨h1, h2, h3⟩ := hb
    constructor
    · rintro ⟨hMX, hmeet⟩
      exact ⟨⟨⟨hMX, by omega, hq⟩, hmeet, h2⟩, h3⟩
    · rintro ⟨⟨⟨hMX, -, -⟩, hmeet, -⟩, -⟩
      exact ⟨hMX, hmeet⟩
  · simp only [Nat.zero_mod, zero_ne_one, false_iff, not_and]
    intro h _
    exact hq h.1.2.2
  · simp only [Nat.zero_mod, zero_ne_one, false_iff, not_and]
    intro h hw
    exact hb ⟨by omega, h.2.2, hw⟩

open Classical in
/-- The parity of a sum is the parity of the number of odd terms. -/
theorem afdSum_mod_two {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ i ∈ s, g i) % 2 = (s.filter (fun i => g i % 2 = 1)).card % 2 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hg
    · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      omega
    · omega

/-! ## The three targets -/

namespace Proved

theorem afdGamma_size (J : Graph) (Q : List (Finset (Fin J.n))) (hQ : ∀ q ∈ Q, q.card ≤ 2)
    (ws wm : Fin J.n → ℕ) (W : ℕ) (hW : 1 ≤ W) (hws : ∀ v, ws v ≤ W) (hwm : ∀ v, wm v ≤ W) :
    (afdGamma J Q).VarsLt (afdVars J) ∧ afdVars J ≤ 3 * (J.n + J.m) ∧
      (afdGamma J Q).occ ≤ 13 * (J.n + J.m) + 2 * Q.length ∧
      (afdForms J ws wm).length = 3 ∧ CoeffLe (afdForms J ws wm) W := by
  refine ⟨afdGamma_varsLt J Q, by unfold afdVars; omega, ?_, rfl, ?_⟩
  · unfold Constraints.occ
    rw [afdGamma_cls, afdGamma_amo]
    simp only [List.map_append, List.sum_append, List.map_nil, List.sum_nil]
    have := afdVertCl_occ J
    have := afdEdgeCl_occ J
    have := afdQCl_occ J Q hQ
    omega
  · intro a ha x hx
    simp only [afdForms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rw [List.eq_of_mem_replicate hx]; exact hW
    · simp only [List.mem_append, List.mem_replicate] at hx
      omega
    · simp only [List.mem_append, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hws i
      · exact hwm i

open Classical in
theorem afdGamma_count (J : Graph) (Q : List (Finset (Fin J.n))) (k' : ℕ)
    (ws wm : Fin J.n → ℕ) (j t : ℕ) :
    (∑ a ∈ Icc (J.n - k') J.n,
        numV (afdVars J) (afdGamma J Q) (afdForms J ws wm) [a, a + j, t]) % 2 =
      ((univ : Finset (Finset (Fin J.n) × Finset (Fin J.n))).filter
        (fun p => J.InFj Q k' j p.1 p.2 ∧ J.afdWeight ws wm p.1 p.2 = t)).card % 2 := by
  rw [afdTotal_eq, afdSum_mod_two]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact afdT_odd J Q k' j ws wm t p.1 p.2

theorem afdGamma_restrict_odd (J : Graph) (Q : List (Finset (Fin J.n))) (k' : ℕ)
    (ws wm : Fin J.n → ℕ) (j t : ℕ) (X M : Finset (Fin J.n)) :
    (∑ a ∈ Icc (J.n - k') J.n,
        numV (afdVars J) ((afdGamma J Q).addUnits (afdFix J X M)) (afdForms J ws wm)
          [a, a + j, t]) % 2 = 1 ↔
      (J.InFj Q k' j X M ∧ J.afdWeight ws wm X M = t) := by
  rw [afdS_eq]
  exact afdT_odd J Q k' j ws wm t X M

end Proved

end SubexpDeletion
