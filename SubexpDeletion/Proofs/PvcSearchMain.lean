module

public import SubexpDeletion.Proofs.PvcSearchHelpers

@[expose] public section

/-!
# Proofs of the targets of `PVCSearch.lean`

* `Proved.isP3Cover_isolate_iff`, `Proved.pvcYes_isolate_insert_iff`: from the
  graph facts of `PvcSearchHelpers.lean`.
* `Proved.selfReduce_correct`: induction on the vertex list, with one helper
  per case (`pvsNil_case`, `pvsZero_case`, `pvsHout_choose`, `pvsHout_skip`).
* `Proved.pvcSearch_correct_and_time`: `pvc` is called once on `(G, k)` and at
  most `n` times on `(G.isolate D, b)` with `b ≤ k` and `|G.isolate D| = |G|`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

namespace Graph

namespace Proved

theorem isolate_size (G : Graph) (D : Finset (Fin G.n)) : (G.isolate D).size = G.size := by
  rfl

theorem isP3Cover_isolate_iff (G : Graph) (D S : Finset (Fin G.n)) :
    (G.isolate D).IsP3Cover S ↔ G.IsP3Cover (S ∪ D) := by
  exact ⟨pvsCover_union_of_isolate G D S, pvsCover_isolate_of_union G D S⟩

end Proved

-- proof of `pvsYes_insert_to` by claude-haiku (fallback, compile round 2)
/-- Forcing `v`, forward direction.
Proof: take `S'` with `|S'| ≤ b` covering `G.isolate (insert v D)`. Put
`S := insert v S'`: `v ∈ S` (`Finset.mem_insert_self`), `|S| ≤ b + 1`
(`pvsCard_insert_le`), and `S` covers `G.isolate D` by
`Proved.isP3Cover_isolate_iff` (both directions) and
`pvsInsert_union_eq v S' D : insert v S' ∪ D = S' ∪ insert v D`. -/
theorem pvsYes_insert_to (G : Graph) (D : Finset (Fin G.n)) (v : Fin G.n) (b : ℕ)
    (h : (G.isolate (insert v D)).PVCYes b) :
    ∃ S : Finset (Fin G.n), v ∈ S ∧ S.card ≤ b + 1 ∧ (G.isolate D).IsP3Cover S := by
  obtain ⟨S', hcard, hcov⟩ := h
  have h2 : G.IsP3Cover (S' ∪ insert v D) := (Proved.isP3Cover_isolate_iff G (insert v D) S').mp hcov
  let T : Finset (Fin G.n) := S'
  have hcardT : T.card ≤ b := hcard
  have h2T : G.IsP3Cover (T ∪ insert v D) := h2
  refine ⟨insert v T, Finset.mem_insert_self _ _, pvsCard_insert_le v hcardT, ?_⟩
  refine (Proved.isP3Cover_isolate_iff G D (insert v T)).mpr ?_
  rw [pvsInsert_union_eq]
  exact h2T

-- proof of `pvsYes_insert_of` by claude-haiku (fallback, compile round 1)
/-- Forcing `v`, backward direction.
Proof: given `S ∋ v` with `|S| ≤ b + 1` covering `G.isolate D`, take
`S.erase v`: its size is `≤ b` (`pvsCard_erase_le`), and it covers
`G.isolate (insert v D)` by `Proved.isP3Cover_isolate_iff` (both directions)
and `pvsErase_union_eq hv D : S.erase v ∪ insert v D = S ∪ D`. -/
theorem pvsYes_insert_of (G : Graph) (D : Finset (Fin G.n)) (v : Fin G.n) (b : ℕ)
    (h : ∃ S : Finset (Fin G.n), v ∈ S ∧ S.card ≤ b + 1 ∧ (G.isolate D).IsP3Cover S) :
    (G.isolate (insert v D)).PVCYes b := by
  obtain ⟨S, hv, hcard, hcov⟩ := h
  have hcovG : G.IsP3Cover (S ∪ D) := (Proved.isP3Cover_isolate_iff G D S).mp hcov
  have hcardE : (S.erase v).card ≤ b := pvsCard_erase_le hv hcard
  refine ⟨S.erase v, hcardE, ?_⟩
  refine (Proved.isP3Cover_isolate_iff G (insert v D) (S.erase v)).mpr ?_
  rw [pvsErase_union_eq hv D]
  exact hcovG

-- proof of `pvsIsolate_empty_yes` by claude-haiku (fallback, compile round 3)
/-- Isolating nothing changes no yes-instance.
Proof: `Proved.isP3Cover_isolate_iff G ∅ S` and `Finset.union_empty` give
`(G.isolate ∅).IsP3Cover S ↔ G.IsP3Cover S`; unfold `PVCYes` and transfer the
witness both ways. -/
theorem pvsIsolate_empty_yes (G : Graph) (k : ℕ) :
    (G.isolate ∅).PVCYes k ↔ G.PVCYes k := by
  constructor
  · rintro ⟨S, hS, hcov⟩
    refine ⟨S, hS, ?_⟩
    let T : Finset (Fin G.n) := S
    have h : G.IsP3Cover (T ∪ ∅) := (Proved.isP3Cover_isolate_iff G ∅ S).mp hcov
    have hT : G.IsP3Cover T := by simpa using h
    exact hT
  · rintro ⟨S, hS, hcov⟩
    refine ⟨S, hS, (Proved.isP3Cover_isolate_iff G ∅ S).mpr ?_⟩
    simpa using hcov

namespace Proved

theorem pvcYes_isolate_insert_iff (G : Graph) (D : Finset (Fin G.n)) (v : Fin G.n) (b : ℕ) :
    (G.isolate (insert v D)).PVCYes b ↔
      ∃ S : Finset (Fin G.n), v ∈ S ∧ S.card ≤ b + 1 ∧ (G.isolate D).IsP3Cover S := by
  exact ⟨pvsYes_insert_to G D v b, pvsYes_insert_of G D v b⟩

end Proved

end Graph

/-! ## Unfolding `selfReduce` and `pvcSearch` -/

/-- `selfReduce` on the empty list returns `D`: `rfl`. -/
theorem pvsSelfReduce_nil (G : Graph) (D : Finset (Fin G.n)) (b : ℕ) :
    PVCSearch.selfReduce G [] D b = pure D := rfl

/-- `selfReduce` with budget `0` returns `D`.
Proof: `simp [PVCSearch.selfReduce]`. -/
theorem pvsSelfReduce_zero (G : Graph) (v : Fin G.n) (vs : List (Fin G.n))
    (D : Finset (Fin G.n)) :
    PVCSearch.selfReduce G (v :: vs) D 0 = pure D := by
  simp [PVCSearch.selfReduce]

/-- One step of `selfReduce` with positive budget, value.
Proof: `simp [PVCSearch.selfReduce, hb]` (then possibly `split <;> rfl`). -/
theorem pvsSelfReduce_eval_cons (M : Model PVCOps ℕ) (G : Graph) (v : Fin G.n)
    (vs : List (Fin G.n)) (D : Finset (Fin G.n)) {b : ℕ} (hb : b ≠ 0) :
    (PVCSearch.selfReduce G (v :: vs) D b).eval M =
      if (pvc (G.isolate (insert v D)) (b - 1)).eval M = true then
        (PVCSearch.selfReduce G vs (insert v D) (b - 1)).eval M
      else (PVCSearch.selfReduce G vs D b).eval M := by
  simp [PVCSearch.selfReduce, hb]
  split <;> rfl

/-- One step of `selfReduce` with positive budget, cost.
Proof: `simp [PVCSearch.selfReduce, hb, Prog.time_bind]`, then
`split <;> rfl` if needed. -/
theorem pvsSelfReduce_time_cons (M : Model PVCOps ℕ) (G : Graph) (v : Fin G.n)
    (vs : List (Fin G.n)) (D : Finset (Fin G.n)) {b : ℕ} (hb : b ≠ 0) :
    (PVCSearch.selfReduce G (v :: vs) D b).time M =
      (pvc (G.isolate (insert v D)) (b - 1)).time M +
        if (pvc (G.isolate (insert v D)) (b - 1)).eval M = true then
          (PVCSearch.selfReduce G vs (insert v D) (b - 1)).time M
        else (PVCSearch.selfReduce G vs D b).time M := by
  simp [PVCSearch.selfReduce, hb, Prog.time_bind]
  split <;> rfl

/-- Value of `pvcSearch`.
Proof: `simp [pvcSearch]`; then `split <;> rfl` or `cases (pvc G k).eval M <;> simp`. -/
theorem pvsPvcSearch_eval (M : Model PVCOps ℕ) (G : Graph) (k : ℕ) :
    (pvcSearch G k).eval M =
      if (pvc G k).eval M = true then
        some ((PVCSearch.selfReduce G (List.finRange G.n) ∅ k).eval M)
      else none := by
  simp [pvcSearch]
  split <;> simp

/-- Cost of `pvcSearch`.
Proof: `simp [pvcSearch, Prog.time_bind]`; then
`cases (pvc G k).eval M <;> simp`. -/
theorem pvsPvcSearch_time (M : Model PVCOps ℕ) (G : Graph) (k : ℕ) :
    (pvcSearch G k).time M =
      (pvc G k).time M +
        if (pvc G k).eval M = true then
          (PVCSearch.selfReduce G (List.finRange G.n) ∅ k).time M
        else 0 := by
  simp [pvcSearch, Prog.time_bind]
  cases (pvc G k).eval M <;> simp

/-! ## The cases of `selfReduce_correct` -/

-- proof of `pvsNil_case` by claude-haiku (fallback, compile round 2)
/-- Base case `vs = []`: `D` covers `G` (and trivially `D ⊆ D`,
`|D| ≤ |D| + b`).
Proof: take `S` with `|S| ≤ b` covering `G.isolate D` from `hyes`. By `hout`
(with `List.not_mem_nil`), every `x ∉ D` is not in `S`, so `S ∪ D = D`
(`pvsUnion_eq_of_out`). By `Graph.Proved.isP3Cover_isolate_iff`, `S ∪ D`
covers `G`; rewrite. -/
theorem pvsNil_case (G : Graph) (D : Finset (Fin G.n)) (b : ℕ)
    (hyes : (G.isolate D).PVCYes b)
    (hout : ∀ v, v ∉ ([] : List (Fin G.n)) → v ∉ D → ∀ S : Finset (Fin G.n),
      S.card ≤ b → (G.isolate D).IsP3Cover S → v ∉ S) :
    G.IsP3Cover D := by
  obtain ⟨S0, hS0, hcov0⟩ := hyes
  let S : Finset (Fin G.n) := S0
  have hS : S.card ≤ b := hS0
  have hcov : (G.isolate D).IsP3Cover S := hcov0
  have hcovG : G.IsP3Cover (S ∪ D) := (Graph.Proved.isP3Cover_isolate_iff G D S).mp hcov
  have hSD : S ∪ D = D := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · rintro (hx | hx)
      · by_contra hxD
        exact hout x (by simp) hxD S hS hcov hx
      · exact hx
    · intro hx
      exact Or.inr hx
  rw [hSD] at hcovG
  exact hcovG

-- proof of `pvsZero_case` by claude-haiku (fallback, compile round 1)
/-- Budget `0`: `D` covers `G`.
Proof: `hyes` gives `S` with `|S| ≤ 0`, so `S = ∅` (`Finset.card_eq_zero`,
`Nat.le_zero`); `Graph.Proved.isP3Cover_isolate_iff` gives that `∅ ∪ D`
covers `G`; `Finset.empty_union`. -/
theorem pvsZero_case (G : Graph) (D : Finset (Fin G.n))
    (hyes : (G.isolate D).PVCYes 0) : G.IsP3Cover D := by
  obtain ⟨S0, hS0, hcov0⟩ := hyes
  let S : Finset (Fin G.n) := S0
  have hS : S.card ≤ 0 := hS0
  have hcov : (G.isolate D).IsP3Cover S := hcov0
  have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  have hcovG : G.IsP3Cover (S ∪ D) := (Graph.Proved.isP3Cover_isolate_iff G D S).mp hcov
  rw [hempty, Finset.empty_union] at hcovG
  exact hcovG

-- proof of `pvsHout_choose` by claude-haiku (fallback, compile round 1)
/-- The invariant survives choosing `v` (budget `b ≠ 0`).
Proof: let `u ∉ vs`, `u ∉ insert v D` and `S` with `|S| ≤ b - 1` covering
`G.isolate (insert v D)`; suppose `u ∈ S`. Then `T := insert v S` has
`|T| ≤ b` (`pvsCard_insert_le`, `omega` with `hb`) and covers `G.isolate D`
(`Graph.Proved.isP3Cover_isolate_iff` twice and `pvsInsert_union_eq`).
Now `u ≠ v` and `u ∉ D` (`Finset.mem_insert`), so `u ∉ v :: vs`
(`List.mem_cons`), and `hout u _ _ T _ _` says `u ∉ T`; but
`u ∈ S ⊆ T` (`Finset.mem_insert_of_mem`). -/
theorem pvsHout_choose (G : Graph) (v : Fin G.n) (vs : List (Fin G.n))
    (D : Finset (Fin G.n)) {b : ℕ} (hb : b ≠ 0)
    (hout : ∀ u, u ∉ v :: vs → u ∉ D → ∀ S : Finset (Fin G.n),
      S.card ≤ b → (G.isolate D).IsP3Cover S → u ∉ S) :
    ∀ u, u ∉ vs → u ∉ insert v D → ∀ S : Finset (Fin G.n),
      S.card ≤ b - 1 → (G.isolate (insert v D)).IsP3Cover S → u ∉ S := by
  intro u hu huD T hT hcov huT
  have hcardR : (insert v T).card ≤ b := by
    have := pvsCard_insert_le v hT
    omega
  have hcovR : (G.isolate D).IsP3Cover (insert v T) := by
    have h1 := (Graph.Proved.isP3Cover_isolate_iff G (insert v D) T).mp hcov
    have h2 : G.IsP3Cover (insert v T ∪ D) := by
      rw [pvsInsert_union_eq]
      exact h1
    exact (Graph.Proved.isP3Cover_isolate_iff G D (insert v T)).mpr h2
  have hne : u ≠ v := by
    rintro rfl
    exact huD (Finset.mem_insert_self _ _)
  have hDu : u ∉ D := fun h => huD (Finset.mem_insert_of_mem h)
  have hnot : u ∉ v :: vs := by
    intro hmem
    rcases List.mem_cons.mp hmem with h | h
    · exact hne h
    · exact hu h
  exact (hout u hnot hDu (insert v T) hcardR hcovR) (Finset.mem_insert_of_mem huT)

-- proof of `pvsHout_skip` by claude-haiku (fallback, compile round 1)
/-- The invariant survives skipping `v` (budget `b ≠ 0`, and
`(G.isolate (insert v D), b - 1)` is a NO-instance).
Proof: let `u ∉ vs`, `u ∉ D`, `S` with `|S| ≤ b` covering `G.isolate D`, and
suppose `u ∈ S`. If `u = v`: `Graph.Proved.pvcYes_isolate_insert_iff G D v (b - 1)`
(with `b - 1 + 1 = b`, `omega`) makes `(G.isolate (insert v D)).PVCYes (b - 1)`,
contradicting `hno`. If `u ≠ v`: `u ∉ v :: vs` (`List.mem_cons`) and
`hout u _ hD S hS hcov` says `u ∉ S`. -/
theorem pvsHout_skip (G : Graph) (v : Fin G.n) (vs : List (Fin G.n))
    (D : Finset (Fin G.n)) {b : ℕ} (hb : b ≠ 0)
    (hno : ¬ (G.isolate (insert v D)).PVCYes (b - 1))
    (hout : ∀ u, u ∉ v :: vs → u ∉ D → ∀ S : Finset (Fin G.n),
      S.card ≤ b → (G.isolate D).IsP3Cover S → u ∉ S) :
    ∀ u, u ∉ vs → u ∉ D → ∀ S : Finset (Fin G.n),
      S.card ≤ b → (G.isolate D).IsP3Cover S → u ∉ S := by
  intro u hu hD S hS hcov huS
  by_cases huv : u = v
  · have hvS : v ∈ S := by
      rw [← huv]
      exact huS
    have hcard : S.card ≤ b - 1 + 1 := by omega
    exact hno ((Graph.Proved.pvcYes_isolate_insert_iff G D v (b - 1)).mpr ⟨S, hvS, hcard, hcov⟩)
  · have hvs : u ∉ v :: vs := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact huv h
      · exact hu h
    exact hout u hvs hD S hS hcov huS

-- proof of `pvsChoose_concl` by claude-haiku (fallback, compile round 1)
/-- Assembling the choose step: from the conclusion for `(insert v D, b - 1)`
get the conclusion for `(D, b)` on the same output `R`.
Proof: `D ⊆ insert v D ⊆ R` (`Finset.subset_insert`, `subset_trans`);
`|R| ≤ |insert v D| + (b - 1) ≤ |D| + b` (`pvsCard_insert_budget v D hb`);
the cover part is unchanged. -/
theorem pvsChoose_concl (G : Graph) (v : Fin G.n) (D R : Finset (Fin G.n)) {b : ℕ}
    (hb : b ≠ 0)
    (h : insert v D ⊆ R ∧ R.card ≤ (insert v D).card + (b - 1) ∧ G.IsP3Cover R) :
    D ⊆ R ∧ R.card ≤ D.card + b ∧ G.IsP3Cover R := by
  obtain ⟨hsub, hcard, hcov⟩ := h
  refine ⟨(Finset.subset_insert v D).trans hsub, ?_, hcov⟩
  have hbud := pvsCard_insert_budget v D hb
  omega

/-! ## The cost of `selfReduce` -/

-- proof of `pvsSelfReduce_time_le` by claude-haiku (fallback, compile round 1)
/-- Each step of `selfReduce` with budget `b ≤ k` costs at most `B` for its
`pvc` call, so the whole run costs at most `|vs| · B`.
Proof: induction on `vs` generalising `D b`. `[]`: `pvsSelfReduce_nil`,
`Prog.time_pure`, so `0 ≤ 0`. `v :: vs`: if `b = 0`, `pvsSelfReduce_zero`,
time `0 ≤ (|vs|+1) B` (`B ≥ 0` from `hB ∅ 0 (Nat.zero_le k)` and
`Nat.cast_nonneg`). Otherwise `pvsSelfReduce_time_cons`, `push_cast`; the
`pvc` term is `≤ B` by `hB (insert v D) (b - 1) (by omega)`; split on the `if`
and use the induction hypothesis with budget `b - 1 ≤ k` or `b ≤ k`;
`List.length_cons`, `push_cast`, `linarith`. -/
theorem pvsSelfReduce_time_le (M : Model PVCOps ℕ) (G : Graph) (k : ℕ) (B : ℝ)
    (hB : ∀ (D' : Finset (Fin G.n)) (b' : ℕ), b' ≤ k →
      (((pvc (G.isolate D') b').time M : ℕ) : ℝ) ≤ B) :
    ∀ (vs : List (Fin G.n)) (D : Finset (Fin G.n)) (b : ℕ), b ≤ k →
      (((PVCSearch.selfReduce G vs D b).time M : ℕ) : ℝ) ≤ vs.length * B := by
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hB ∅ 0 (Nat.zero_le k))
  intro vs
  induction vs with
  | nil =>
    intro D b _
    have hz : (PVCSearch.selfReduce G [] D b).time M = 0 := by
      rw [pvsSelfReduce_nil]
      rfl
    rw [hz]
    simp
  | cons v vs ih =>
    intro D b hbk
    by_cases hb : b = 0
    · subst hb
      have hz : (PVCSearch.selfReduce G (v :: vs) D 0).time M = 0 := by
        rw [pvsSelfReduce_zero]
        rfl
      rw [hz, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [pvsSelfReduce_time_cons M G v vs D hb]
      have hpvc := hB (insert v D) (b - 1) (by omega)
      push_cast
      split_ifs with hok
      · have ih' := ih (insert v D) (b - 1) (by omega)
        push_cast [List.length_cons] at ih' ⊢
        linarith
      · have ih' := ih D b hbk
        push_cast [List.length_cons] at ih' ⊢
        linarith

namespace Proved

theorem selfReduce_correct (M : Model PVCOps ℕ) (hM : PVCAdmissible M) (G : Graph)
    (vs : List (Fin G.n)) (D : Finset (Fin G.n)) (b : ℕ)
    (hyes : (G.isolate D).PVCYes b)
    (hout : ∀ v, v ∉ vs → v ∉ D → ∀ S : Finset (Fin G.n),
      S.card ≤ b → (G.isolate D).IsP3Cover S → v ∉ S) :
    D ⊆ (PVCSearch.selfReduce G vs D b).eval M ∧
      ((PVCSearch.selfReduce G vs D b).eval M).card ≤ D.card + b ∧
      G.IsP3Cover ((PVCSearch.selfReduce G vs D b).eval M) := by
  induction vs generalizing D b with
  | nil =>
    rw [pvsSelfReduce_nil, Prog.eval_pure]
    exact ⟨Finset.Subset.refl D, Nat.le_add_right _ _, pvsNil_case G D b hyes hout⟩
  | cons v vs ih =>
    by_cases hb : b = 0
    · subst hb
      rw [pvsSelfReduce_zero, Prog.eval_pure]
      exact ⟨Finset.Subset.refl D, Nat.le_add_right _ _, pvsZero_case G D hyes⟩
    · rw [pvsSelfReduce_eval_cons M G v vs D hb]
      by_cases hok : (pvc (G.isolate (insert v D)) (b - 1)).eval M = true
      · simp only [hok, ↓reduceIte]
        have hyes' := (pvsPvc_eval_iff M hM _ _).mp hok
        exact pvsChoose_concl G v D _ hb
          (ih (insert v D) (b - 1) hyes' (pvsHout_choose G v vs D hb hout))
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        have hno : ¬ (G.isolate (insert v D)).PVCYes (b - 1) :=
          fun h => hok ((pvsPvc_eval_iff M hM _ _).mpr h)
        exact ih D b hyes (pvsHout_skip G v vs D hb hno hout)

theorem pvcSearch_correct_and_time (M : Model PVCOps ℕ) (hM : PVCAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      (match (pvcSearch G k).eval M with
        | none => ¬ G.PVCYes k
        | some S => S.card ≤ k ∧ G.IsP3Cover S) ∧
      (((pvcSearch G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by
  obtain ⟨C, hC⟩ := pvsPvc_time_le M hM
  refine ⟨C + 1, fun G k => ⟨?_, ?_⟩⟩
  · rw [pvsPvcSearch_eval]
    by_cases hok : (pvc G k).eval M = true
    · simp only [hok, ↓reduceIte]
      have hyes : (G.isolate ∅).PVCYes k :=
        (Graph.pvsIsolate_empty_yes G k).mpr ((pvsPvc_eval_iff M hM G k).mp hok)
      have h := Proved.selfReduce_correct M hM G (List.finRange G.n) ∅ k hyes
        (fun v hv => absurd (List.mem_finRange v) hv)
      simp only [Finset.card_empty, zero_add] at h
      exact ⟨h.2.1, h.2.2⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      exact fun h => hok ((pvsPvc_eval_iff M hM G k).mpr h)
  · have hB : ∀ (D' : Finset (Fin G.n)) (b' : ℕ), b' ≤ k →
        (((pvc (G.isolate D') b').time M : ℕ) : ℝ) ≤
          2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by
      intro D' b' hb'
      have := hC (G.isolate D') b' k hb'
      rwa [Graph.Proved.isolate_size] at this
    have h₂ : (((if (pvc G k).eval M = true then
          (PVCSearch.selfReduce G (List.finRange G.n) ∅ k).time M else 0 : ℕ)) : ℝ) ≤
        G.n * (2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C) := by
      split
      · have := pvsSelfReduce_time_le M G k _ hB (List.finRange G.n) ∅ k le_rfl
        rwa [List.length_finRange] at this
      · push_cast
        have : (0 : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by positivity
        positivity
    rw [pvsPvcSearch_time, Nat.cast_add]
    exact pvsFinal_bound C G.size G.n k _ _ (Nat.le_add_right _ _) (hC G k k le_rfl) h₂

end Proved

end SubexpDeletion
