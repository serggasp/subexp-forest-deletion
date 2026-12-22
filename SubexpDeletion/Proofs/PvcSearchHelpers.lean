module

public import SubexpDeletion.PVCSearch
public import SubexpDeletion.PvcMain

@[expose] public section

/-!
# Helper lemmas for `PVCSearch.lean`: graph and finset facts

* `G.isolate D` turns every edge meeting `D` into a loop, so its adjacency is
  that of `G` restricted to vertices outside `D` (`pvsIsolate_adj_iff`).
* Consequently `S` covers `G.isolate D` iff `S ∪ D` covers `G`
  (`pvsCover_isolate_of_union`, `pvsCover_union_of_isolate`).
* Small finset facts about `insert`, `erase` and `∪` used by the
  self-reduction (`pvsInsert_union_eq`, `pvsErase_union_eq`, ...).
* `pvc` is a correct decision procedure (`pvsPvc_eval_iff`) and its cost
  is bounded uniformly for parameters `≤ k` (`pvsPvc_time_le`), both from the
  proved `Proved.pvc_correct_and_time` of `PvcMain.lean`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

namespace Graph

/-! ## Adjacency in `G.isolate D` -/

-- proof of `pvsIsolate_ends_of_meets` by claude-haiku (fallback, compile round 1)
/-- An edge meeting `D` becomes a loop.
Proof: `unfold isolate; simp only [if_pos h]`; the result is `s(x, x)` with
`x := (G.ends e).out.1`. -/
theorem pvsIsolate_ends_of_meets (G : Graph) (D : Finset (Fin G.n)) (e : Fin G.m)
    (h : ∃ v ∈ G.ends e, v ∈ D) :
    (G.isolate D).ends e = s((G.ends e).out.1, (G.ends e).out.1) := by
  unfold isolate
  simp only [if_pos h]

-- proof of `pvsIsolate_ends_of_not_meets` by claude-haiku (fallback, compile round 1)
/-- An edge missing `D` is unchanged.
Proof: `unfold isolate; simp only [if_neg h]`. -/
theorem pvsIsolate_ends_of_not_meets (G : Graph) (D : Finset (Fin G.n)) (e : Fin G.m)
    (h : ¬ ∃ v ∈ G.ends e, v ∈ D) :
    (G.isolate D).ends e = G.ends e := by
  unfold isolate
  simp only [if_neg h]

-- proof of `pvsLoop_ne_pair` by claude-haiku (fallback, compile round 1)
/-- A loop is not `s(u, v)` for distinct `u, v`.
Proof: from `s(x, x) = s(u, v)`, `Sym2.eq_iff` gives `x = u ∧ x = v` or
`x = v ∧ x = u`; either way `u = v`. -/
theorem pvsLoop_ne_pair {α : Type*} {x u v : α} (huv : u ≠ v) : s(x, x) ≠ s(u, v) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact huv (h1.symm.trans h2)
  · exact huv (h2.symm.trans h1)

-- proof of `pvsIsolate_adj_iff` by claude-haiku (fallback, compile round 2)
/-- Adjacency in `G.isolate D` is adjacency in `G` between vertices outside `D`.
Proof. (→) Let `e` with `(G.isolate D).ends e = s(u, v)`, `u ≠ v`. If `e`
meets `D`, `pvsIsolate_ends_of_meets` makes it a loop, contradicting
`pvsLoop_ne_pair`. Otherwise `pvsIsolate_ends_of_not_meets` gives
`G.ends e = s(u, v)`, so `G.Adj u v`, and `u, v ∉ D` since `u, v ∈ G.ends e`
(`Sym2.mem_mk_left`, `Sym2.mem_mk_right`) and `e` does not meet `D`.
(←) Given `G.ends e = s(u, v)` with `u, v ∉ D`, `e` does not meet `D` (every
end is `u` or `v`, `Sym2.mem_iff`), so `pvsIsolate_ends_of_not_meets` gives
`(G.isolate D).ends e = s(u, v)`. -/
theorem pvsIsolate_adj_iff (G : Graph) (D : Finset (Fin G.n)) (u v : Fin G.n) :
    (G.isolate D).Adj u v ↔ G.Adj u v ∧ u ∉ D ∧ v ∉ D := by
  simp only [Graph.Adj]
  constructor
  · rintro ⟨huv, e, he⟩
    by_cases h : ∃ w ∈ G.ends e, w ∈ D
    · rw [pvsIsolate_ends_of_meets G D e h] at he
      exact absurd he (pvsLoop_ne_pair huv)
    · rw [pvsIsolate_ends_of_not_meets G D e h] at he
      have hu : u ∉ D := fun hu => h ⟨u, by rw [he]; exact Sym2.mem_mk_left _ _, hu⟩
      have hv : v ∉ D := fun hv => h ⟨v, by rw [he]; exact Sym2.mem_mk_right _ _, hv⟩
      exact ⟨⟨huv, e, he⟩, hu, hv⟩
  · rintro ⟨⟨huv, e, he⟩, hu, hv⟩
    refine ⟨huv, e, ?_⟩
    have h : ¬ ∃ w ∈ G.ends e, w ∈ D := by
      rintro ⟨w, hw, hwD⟩
      rw [he, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hu hwD
      · exact hv hwD
    exact (pvsIsolate_ends_of_not_meets G D e h).trans he

/-! ## Covers of `G.isolate D` -/

-- proof of `pvsCover_isolate_of_union` by claude-haiku (fallback, compile round 1)
/-- If `S ∪ D` covers `G` then `S` covers `G.isolate D`.
Proof: take a path `u – v – w` of `G.isolate D`; by `pvsIsolate_adj_iff` it is
a path of `G` with `u, v, w ∉ D`. The cover `S ∪ D` contains one of them
(`Finset.mem_union`), and it is not in `D`, so it is in `S`. -/
theorem pvsCover_isolate_of_union (G : Graph) (D S : Finset (Fin G.n))
    (h : G.IsP3Cover (S ∪ D)) : (G.isolate D).IsP3Cover S := by
  unfold IsP3Cover at h ⊢
  intro u v w huv hvw huw
  have h1 := (pvsIsolate_adj_iff G D u v).mp huv
  have h2 := (pvsIsolate_adj_iff G D v w).mp hvw
  rcases h u v w h1.1 h2.1 huw with ha | ha | ha
  · rcases Finset.mem_union.mp ha with hS | hD
    · exact Or.inl hS
    · exact absurd hD h1.2.1
  · rcases Finset.mem_union.mp ha with hS | hD
    · exact Or.inr (Or.inl hS)
    · exact absurd hD h1.2.2
  · rcases Finset.mem_union.mp ha with hS | hD
    · exact Or.inr (Or.inr hS)
    · exact absurd hD h2.2.2

-- proof of `pvsCover_union_of_isolate` by claude-haiku (fallback, compile round 1)
/-- If `S` covers `G.isolate D` then `S ∪ D` covers `G`.
Proof: take a path `u – v – w` of `G`. If one of `u, v, w` is in `D`, it is in
`S ∪ D`. Otherwise, by `pvsIsolate_adj_iff` it is a path of `G.isolate D`, so
one of them is in `S ⊆ S ∪ D`. (Use `by_cases` on `u ∈ D`, `v ∈ D`, `w ∈ D`.) -/
theorem pvsCover_union_of_isolate (G : Graph) (D S : Finset (Fin G.n))
    (h : (G.isolate D).IsP3Cover S) : G.IsP3Cover (S ∪ D) := by
  unfold IsP3Cover at h ⊢
  intro u v w huv hvw huw
  by_cases hu : u ∈ D
  · exact Or.inl (Finset.mem_union_right _ hu)
  by_cases hv : v ∈ D
  · exact Or.inr (Or.inl (Finset.mem_union_right _ hv))
  by_cases hw : w ∈ D
  · exact Or.inr (Or.inr (Finset.mem_union_right _ hw))
  have hA : (G.isolate D).Adj u v := (pvsIsolate_adj_iff G D u v).mpr ⟨huv, hu, hv⟩
  have hB : (G.isolate D).Adj v w := (pvsIsolate_adj_iff G D v w).mpr ⟨hvw, hv, hw⟩
  rcases h u v w hA hB huw with ha | ha | ha
  · exact Or.inl (Finset.mem_union_left _ ha)
  · exact Or.inr (Or.inl (Finset.mem_union_left _ ha))
  · exact Or.inr (Or.inr (Finset.mem_union_left _ ha))

-- proof of `pvsIsP3Cover_mono` by claude-haiku (fallback, compile round 1)
/-- A superset of a cover is a cover.
Proof: unfold `IsP3Cover`; each of the three disjuncts transfers along `hST`. -/
theorem pvsIsP3Cover_mono (G : Graph) {S T : Finset (Fin G.n)} (hST : S ⊆ T)
    (h : G.IsP3Cover S) : G.IsP3Cover T := by
  unfold IsP3Cover at h ⊢
  intro u v w huv hvw huw
  rcases h u v w huv hvw huw with a | a | a
  · exact Or.inl (hST a)
  · exact Or.inr (Or.inl (hST a))
  · exact Or.inr (Or.inr (hST a))

end Graph

/-! ## Finset facts -/

-- proof of `pvsInsert_union_eq` by claude-haiku (fallback, compile round 1)
/-- `insert v S ∪ D = S ∪ insert v D`.
Proof: `ext x; simp [Finset.mem_union, Finset.mem_insert]; tauto`. -/
theorem pvsInsert_union_eq {α : Type*} [DecidableEq α] (v : α) (S D : Finset α) :
    insert v S ∪ D = S ∪ insert v D := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

-- proof of `pvsErase_union_eq` by claude-haiku (fallback, compile round 1)
/-- For `v ∈ S`: `S.erase v ∪ insert v D = S ∪ D`.
Proof: `ext x; simp [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]`,
then case on `x = v` (using `hv`); `tauto`. -/
theorem pvsErase_union_eq {α : Type*} [DecidableEq α] {v : α} {S : Finset α} (hv : v ∈ S)
    (D : Finset α) : S.erase v ∪ insert v D = S ∪ D := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  by_cases hx : x = v
  · subst hx
    simp [hv]
  · simp only [hx, ne_eq, not_false_eq_true, true_and, false_or]

-- proof of `pvsCard_insert_le` by claude-haiku (fallback, compile round 1)
/-- `|insert v S| ≤ b + 1` when `|S| ≤ b`.
Proof: `Finset.card_insert_le` and `omega`. -/
theorem pvsCard_insert_le {α : Type*} [DecidableEq α] (v : α) {S : Finset α} {b : ℕ}
    (h : S.card ≤ b) : (insert v S).card ≤ b + 1 := by
  have := Finset.card_insert_le v S
  omega

-- proof of `pvsCard_erase_le` by claude-haiku (fallback, compile round 1)
/-- `|S.erase v| ≤ b` when `v ∈ S` and `|S| ≤ b + 1`.
Proof: `Finset.card_erase_of_mem hv` and `omega`. -/
theorem pvsCard_erase_le {α : Type*} [DecidableEq α] {v : α} {S : Finset α} {b : ℕ}
    (hv : v ∈ S) (h : S.card ≤ b + 1) : (S.erase v).card ≤ b := by
  rw [Finset.card_erase_of_mem hv]
  omega

-- proof of `pvsCard_insert_budget` by claude-haiku (fallback, compile round 1)
/-- `|insert v D| + (b - 1) ≤ |D| + b` for `b ≠ 0`.
Proof: `Finset.card_insert_le` and `omega`. -/
theorem pvsCard_insert_budget {α : Type*} [DecidableEq α] (v : α) (D : Finset α) {b : ℕ}
    (hb : b ≠ 0) : (insert v D).card + (b - 1) ≤ D.card + b := by
  have := Finset.card_insert_le v D
  omega

-- proof of `pvsUnion_eq_of_out` by claude-haiku (fallback, compile round 1)
/-- If every element of `S` outside `D` is excluded, then `S ∪ D = D`.
Proof: `Finset.union_eq_right.mpr`; for `x ∈ S`, `by_contra hx` and apply `h`. -/
theorem pvsUnion_eq_of_out {α : Type*} [DecidableEq α] {S D : Finset α}
    (h : ∀ x, x ∉ D → x ∉ S) : S ∪ D = D := by
  apply Finset.union_eq_right.mpr
  intro x hx
  by_contra hxD
  exact h x hxD hx

/-! ## The decision subroutine `pvc` -/

-- proof of `pvsPvc_eval_iff` by claude-haiku (fallback, compile round 1)
/-- `pvc` decides 3-Path Vertex Cover: the first component of
`Proved.pvc_correct_and_time M hM` (obtain its constant `C` and apply to `G k`). -/
theorem pvsPvc_eval_iff (M : Model PVCOps ℕ) (hM : PVCAdmissible M) (G : Graph) (k : ℕ) :
    (pvc G k).eval M = true ↔ G.PVCYes k := by
  obtain ⟨C, hC⟩ := Proved.pvc_correct_and_time M hM
  exact (hC G k).1

-- proof of `pvsTwoPow_satExp_mono` by claude-haiku (fallback, compile round 1)
/-- `2 ^ (C · satExp b) ≤ 2 ^ (C · satExp k)` for `b ≤ k`.
Proof: `Real.rpow_le_rpow_of_exponent_le (by norm_num)`, then
`mul_le_mul_of_nonneg_left` with `satExp_mono (Nat.cast_nonneg b)
(by exact_mod_cast hbk)` and `Nat.cast_nonneg C`. -/
theorem pvsTwoPow_satExp_mono (C : ℕ) {b k : ℕ} (hbk : b ≤ k) :
    (2 : ℝ) ^ ((C : ℝ) * satExp b) ≤ 2 ^ ((C : ℝ) * satExp k) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C)
  exact satExp_mono (Nat.cast_nonneg b) (by exact_mod_cast hbk)

-- proof of `pvsPvc_time_le` by claude-haiku (fallback, compile round 1)
/-- A uniform cost bound for `pvc` with parameter at most `k`.
Proof: `obtain ⟨C, hC⟩ := Proved.pvc_correct_and_time M hM`; use `C`. For
`b ≤ k`, `(hC G b).2` bounds the time by `2^(C satExp b) (|G|+2)^C`; finish
with `pvsTwoPow_satExp_mono C hbk` and `mul_le_mul_of_nonneg_right`
(`positivity` for `(|G|+2)^C ≥ 0`). -/
theorem pvsPvc_time_le (M : Model PVCOps ℕ) (hM : PVCAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (b k : ℕ), b ≤ k →
      (((pvc G b).time M : ℕ) : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by
  obtain ⟨C, hC⟩ := Proved.pvc_correct_and_time M hM
  refine ⟨C, fun G b k hbk => ?_⟩
  have h1 := (hC G b).2
  have h2 := pvsTwoPow_satExp_mono C hbk
  have h3 : (0 : ℝ) ≤ ((G.size : ℝ) + 2) ^ C := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)

-- proof of `pvsFinal_bound` by claude-haiku (fallback, compile round 1)
/-- The final arithmetic for `pvcSearch`: if `T₁ ≤ B` and `T₂ ≤ n B` with
`B = 2^(C satExp k) (S+2)^C` and `n ≤ S`, then
`T₁ + T₂ ≤ 2^((C+1) satExp k) (S+2)^(C+1)`.
Proof: `T₁ + T₂ ≤ (n + 1) B ≤ (S + 2) B` (`B ≥ 0` by `positivity`);
`(S + 2) B = 2^(C satExp k) (S+2)^(C+1)` (`pow_succ`, `ring`), and
`bound_mono (Nat.le_succ C) S k` finishes. -/
theorem pvsFinal_bound (C S n k : ℕ) (T₁ T₂ : ℝ) (hn : n ≤ S)
    (h₁ : T₁ ≤ 2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C)
    (h₂ : T₂ ≤ n * (2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C)) :
    T₁ + T₂ ≤ 2 ^ ((C + 1 : ℕ) * satExp k) * ((S : ℝ) + 2) ^ (C + 1) := by
  have hB : (0 : ℝ) ≤ 2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C := by positivity
  have hn' : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hs : (0 : ℝ) ≤ satExp k := satExp_nonneg (Nat.cast_nonneg k)
  have hmul : (n : ℝ) * (2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C) ≤
      (S : ℝ) * (2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C) :=
    mul_le_mul_of_nonneg_right hn' hB
  have key : T₁ + T₂ ≤ ((S : ℝ) + 2) * (2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C) := by
    nlinarith [h₁, h₂, hmul, hB]
  have step2 : ((S : ℝ) + 2) * (2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C) =
      (2 : ℝ) ^ ((C : ℝ) * satExp k) * ((S : ℝ) + 2) ^ (C + 1) := by
    ring
  have hpow : (2 : ℝ) ^ ((C : ℝ) * satExp k) ≤ 2 ^ (((C + 1 : ℕ) : ℝ) * satExp k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith [hs])
  calc T₁ + T₂ ≤ ((S : ℝ) + 2) * (2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C) := key
    _ = (2 : ℝ) ^ ((C : ℝ) * satExp k) * ((S : ℝ) + 2) ^ (C + 1) := step2
    _ ≤ 2 ^ (((C + 1 : ℕ) : ℝ) * satExp k) * ((S : ℝ) + 2) ^ (C + 1) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)

end SubexpDeletion
