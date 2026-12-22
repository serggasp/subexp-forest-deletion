module

public import SubexpDeletion.RingCSP

@[expose] public section

/-!
# Bookkeeping lemmas for CNF formulas

`Sat`, `Width3` and `VarsLt` distribute over `++`; `Sat` and `countP` only
depend on the variables below a bound; the lemmas on constraints with unit
clauses added are used by the self-reductions.
-/

open Finset

namespace SubexpDeletion

/-! ## CNF bookkeeping -/

/-- Negation flips the value: unfold `Lit.neg`, `Lit.eval`, case on `l.pos`. -/
theorem lit_eval_neg (β : ℕ → Bool) (l : Lit) : l.neg.eval β = !l.eval β := by
  cases l with
  | mk v p => cases p <;> simp [Lit.neg, Lit.eval]

/-- `Sat` of an append is the conjunction: `List.mem_append`. -/
theorem sat_append (β : ℕ → Bool) (φ ψ : CNF) :
    CNF.Sat β (φ ++ ψ) ↔ CNF.Sat β φ ∧ CNF.Sat β ψ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

/-- `Sat` of a cons: `List.mem_cons`. -/
theorem sat_cons (β : ℕ → Bool) (c : Clause) (φ : CNF) :
    CNF.Sat β (c :: φ) ↔ (∃ l ∈ c, l.eval β = true) ∧ CNF.Sat β φ := by
  constructor
  · intro h
    exact ⟨h c (List.mem_cons_self), fun d hd => h d (List.mem_cons_of_mem _ hd)⟩
  · rintro ⟨h1, h2⟩ d hd
    rcases List.mem_cons.mp hd with hd | hd
    · rw [hd]; exact h1
    · exact h2 d hd

/-- `Width3` of an append: `List.mem_append`. -/
theorem width3_append (φ ψ : CNF) :
    CNF.Width3 (φ ++ ψ) ↔ CNF.Width3 φ ∧ CNF.Width3 ψ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

/-- `VarsLt` of an append: `List.mem_append`. -/
theorem varsLt_append (N : ℕ) (φ ψ : CNF) :
    CNF.VarsLt N (φ ++ ψ) ↔ CNF.VarsLt N φ ∧ CNF.VarsLt N ψ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

/-- `VarsLt` is monotone in the bound: `lt_of_lt_of_le`. -/
theorem varsLt_mono {N N' : ℕ} {φ : CNF} (h : N ≤ N') (hφ : CNF.VarsLt N φ) :
    CNF.VarsLt N' φ := by
  intro c hc l hl
  exact lt_of_lt_of_le (hφ c hc l hl) h

/-- A literal on a variable below `N` has the same value under assignments
agreeing below `N`: unfold `Lit.eval`, rewrite with the agreement. -/
theorem lit_eval_congr {N : ℕ} {β β' : ℕ → Bool} (h : ∀ v < N, β v = β' v) {l : Lit}
    (hl : l.var < N) : l.eval β = l.eval β' := by
  unfold Lit.eval
  rw [h l.var hl]

/-- `Sat` only depends on the variables below a bound of `φ`: `lit_eval_congr`
in every clause. -/
theorem sat_congr {N : ℕ} {β β' : ℕ → Bool} (h : ∀ v < N, β v = β' v) {φ : CNF}
    (hφ : CNF.VarsLt N φ) : CNF.Sat β φ ↔ CNF.Sat β' φ := by
  have key : ∀ α α' : ℕ → Bool, (∀ v < N, α v = α' v) → CNF.Sat α φ → CNF.Sat α' φ := by
    intro α α' hα hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, by rw [← lit_eval_congr hα (hφ c hc l hl)]; exact hv⟩
  exact ⟨key β β' h, key β' β (fun v hv => (h v hv).symm)⟩

/-- `countP` only depends on the values of the literals: `List.countP_congr`
and `lit_eval_congr`. -/
theorem countP_congr_lt {ys : List Lit} {n : ℕ} (hys : ∀ y ∈ ys, y.var < n) {β α : ℕ → Bool}
    (h : ∀ v < n, β v = α v) :
    ys.countP (fun y => y.eval β) = ys.countP (fun y => y.eval α) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.countP_cons]
    rw [lit_eval_congr h (hys y (by simp)), ih (fun z hz => hys z (by simp [hz]))]

/-! ## Satisfaction -/

/-- `Sat` of `Γ` only depends on the variables below a bound of `Γ`. -/
theorem cons_sat_congr {N : ℕ} {β β' : ℕ → Bool} (h : ∀ v < N, β v = β' v) {Γ : Constraints}
    (hΓ : Γ.VarsLt N) : Γ.Sat β ↔ Γ.Sat β' := by
  unfold Constraints.Sat
  rw [sat_congr h hΓ.1]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha => by rw [← countP_congr_lt (hΓ.2 a ha) h]; exact h2 a ha⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha => by rw [countP_congr_lt (hΓ.2 a ha) h]; exact h2 a ha⟩

/-- `Sat` of `Γ` with unit clauses added. -/
theorem cons_sat_addUnits (β : ℕ → Bool) (Γ : Constraints) (ls : List Lit) :
    (Γ.addUnits ls).Sat β ↔ Γ.Sat β ∧ ∀ l ∈ ls, l.eval β = true := by
  unfold Constraints.addUnits Constraints.Sat
  simp only [sat_append]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h3⟩, fun l hl => ?_⟩
    obtain ⟨l', hl', he⟩ := h2 [l] (List.mem_map.2 ⟨l, hl, rfl⟩)
    rw [List.mem_singleton] at hl'
    subst hl'
    exact he
  · rintro ⟨⟨h1, h3⟩, h2⟩
    refine ⟨⟨h1, fun c hc => ?_⟩, h3⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
    exact ⟨l, List.mem_singleton_self _, h2 l hl⟩

/-- `VarsLt` with unit clauses added. -/
theorem cons_varsLt_addUnits {N : ℕ} {Γ : Constraints} {ls : List Lit} (hΓ : Γ.VarsLt N)
    (hls : ∀ l ∈ ls, l.var < N) : (Γ.addUnits ls).VarsLt N := by
  refine ⟨(varsLt_append _ _ _).2 ⟨hΓ.1, fun c hc l hl => ?_⟩, hΓ.2⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hc
  rw [List.mem_singleton] at hl
  subst hl
  exact hls _ hl'

/-- Literal occurrences with unit clauses added. -/
theorem cons_occ_addUnits (Γ : Constraints) (ls : List Lit) :
    (Γ.addUnits ls).occ = Γ.occ + ls.length := by
  unfold Constraints.addUnits Constraints.occ
  simp only [List.map_append, List.sum_append, List.map_map]
  have : (ls.map (List.length ∘ fun l : Lit => [l])).sum = ls.length := by
    induction ls with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; simp [ih]; omega
  rw [this]
  omega

/-- The number of constraints with unit clauses added. -/
theorem cons_len_addUnits (Γ : Constraints) (ls : List Lit) :
    (Γ.addUnits ls).cls.length + (Γ.addUnits ls).amo.length =
      Γ.cls.length + Γ.amo.length + ls.length := by
  unfold Constraints.addUnits
  simp only [List.length_append, List.length_map]
  omega

/-- The number of constraints after padding. -/
theorem cons_len_pad (N d : ℕ) (Γ : Constraints) :
    (Γ.pad N d).cls.length + (Γ.pad N d).amo.length = Γ.cls.length + Γ.amo.length + d := by
  unfold Constraints.pad
  rw [cons_len_addUnits]
  simp

end SubexpDeletion
