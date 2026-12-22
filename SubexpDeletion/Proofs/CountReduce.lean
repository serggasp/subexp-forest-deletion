module

public import SubexpDeletion.Randomized
public import SubexpDeletion.CnfBasic

@[expose] public section

/-!
# The numbers `N_v` and self-reduction with counts

General facts about `numV` and `countReduce`, used by `thm:pd` and
`thm:afd`, and the proofs of `numV_split` and `numV_pad` (`lem:afd-count`).

* `Constraints.Sat` only depends on the variables below a bound
  (`cons_sat_congr`) and on the clauses as a set (`numV_congr_cls`).
* Splitting on a literal: `numV N Γ = numV N (Γ + [x]) + numV N (Γ + [¬x])`
  pointwise (`numV_split1`).
* Padding keeps every number (`numV_pad`).
* `countReduce` with a correct `count` oracle and a test `good` that survives
  splitting returns one of `x`, `¬x` for each literal `x`, in order, and the
  final restriction passes the test (`cr_spec`); it makes one `count` query
  per literal (`cr_time`) and reads no tape (`cr_tape`).
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion


/-! ## The numbers `N_v` -/

open Classical in
/-- `numV` only depends on `Sat`. -/
theorem numV_congr {N : ℕ} {Γ Γ' : Constraints} (h : ∀ β, Γ.Sat β ↔ Γ'.Sat β)
    (forms : List (List ℕ)) (v : List ℕ) : numV N Γ forms v = numV N Γ' forms v := by
  unfold numV
  congr 1
  ext α
  simp [h]

/-- `numV` only depends on the clauses as a set. -/
theorem numV_congr_cls {N : ℕ} {Γ Γ' : Constraints} (hc : ∀ c, c ∈ Γ.cls ↔ c ∈ Γ'.cls)
    (ha : Γ.amo = Γ'.amo) (forms : List (List ℕ)) (v : List ℕ) :
    numV N Γ forms v = numV N Γ' forms v := by
  refine numV_congr (fun β => ?_) forms v
  unfold Constraints.Sat CNF.Sat
  rw [ha]
  simp only [hc]

open Classical in
/-- Splitting on a literal `x` with `x.var < N`. -/
theorem numV_split1 (N : ℕ) (Γ : Constraints) (forms : List (List ℕ)) (v : List ℕ)
    (x : Lit) (hx : x.var < N) :
    numV N Γ forms v =
      numV N (Γ.addUnits [x]) forms v + numV N (Γ.addUnits [x.neg]) forms v := by
  unfold numV
  rw [← Finset.card_filter_add_card_filter_not
    (fun α : Fin N → Bool => x.eval (CNF.extend α) = true)]
  congr 1
  · congr 1
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cons_sat_addUnits,
      List.mem_singleton, forall_eq]
    tauto
  · congr 1
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cons_sat_addUnits,
      List.mem_singleton, forall_eq, lit_eval_neg, Bool.not_eq_true']
    simp only [Bool.not_eq_true]
    tauto

namespace Proved

theorem numV_split (N : ℕ) (Γ : Constraints) (forms : List (List ℕ)) (v : List ℕ)
    (ls : List Lit) (x : Lit) (hx : x.var < N) :
    numV N (Γ.addUnits ls) forms v =
      numV N (Γ.addUnits (x :: ls)) forms v + numV N (Γ.addUnits (x.neg :: ls)) forms v := by
  rw [numV_split1 N (Γ.addUnits ls) forms v x hx]
  have key : ∀ y : Lit, numV N ((Γ.addUnits ls).addUnits [y]) forms v =
      numV N (Γ.addUnits (y :: ls)) forms v := by
    intro y
    refine numV_congr (fun β => ?_) forms v
    simp only [cons_sat_addUnits, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
      List.not_mem_nil, or_false, forall_eq]
    tauto
  rw [key, key]

end Proved

/-- The restriction of an assignment of `N + d` variables to the first `N`. -/
def restrictAssign {N d : ℕ} (α : Fin (N + d) → Bool) : Fin N → Bool :=
  fun i => α (Fin.castAdd d i)

/-- Extend an assignment of `N` variables by `false` to `N + d`. -/
def padAssign {N d : ℕ} (α : Fin N → Bool) : Fin (N + d) → Bool :=
  fun i => if h : i.val < N then α ⟨i.val, h⟩ else false

theorem extend_padAssign {N d : ℕ} (α : Fin N → Bool) :
    CNF.extend (padAssign (d := d) α) = CNF.extend α := by
  funext i
  unfold CNF.extend padAssign
  by_cases h : i < N
  · simp [h, show i < N + d by omega]
  · simp only [h, dite_false]
    split_ifs <;> rfl

theorem linVal_padAssign {N d : ℕ} (a : List ℕ) (α : Fin N → Bool) :
    linVal (N + d) a (padAssign α) = linVal N a α := by
  unfold linVal
  rw [Fin.sum_univ_add]
  simp [padAssign]

namespace Proved

open Classical in
theorem numV_pad (N d : ℕ) (Γ : Constraints) (forms : List (List ℕ)) (v : List ℕ)
    (hΓ : Γ.VarsLt N) :
    numV (N + d) (Γ.pad N d) forms v = numV N Γ forms v := by
  unfold numV
  refine Finset.card_nbij' restrictAssign padAssign ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα ⊢
    obtain ⟨hs, hv⟩ := hα
    unfold Constraints.pad at hs
    rw [cons_sat_addUnits] at hs
    obtain ⟨hs, hu⟩ := hs
    have hz : ∀ i : Fin (N + d), N ≤ i.val → α i = false := by
      intro i hi
      have := hu ⟨i.val, false⟩ (List.mem_map.2 ⟨i.val - N, List.mem_range.2 (by omega),
        by simp; omega⟩)
      simpa [Lit.eval, CNF.extend, i.isLt] using this
    have hpa : padAssign (d := d) (restrictAssign α) = α := by
      funext i
      unfold padAssign restrictAssign
      split_ifs with h
      · rfl
      · exact (hz i (by omega)).symm
    rw [← hpa] at hs hv
    rw [extend_padAssign] at hs
    refine ⟨hs, ?_⟩
    rw [← hv]
    simp only [linVal_padAssign]
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα ⊢
    obtain ⟨hs, hv⟩ := hα
    refine ⟨?_, by simp only [linVal_padAssign]; exact hv⟩
    unfold Constraints.pad
    rw [cons_sat_addUnits, extend_padAssign]
    refine ⟨hs, fun l hl => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
    simp [Lit.eval, CNF.extend]
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα
    obtain ⟨hs, -⟩ := hα
    unfold Constraints.pad at hs
    rw [cons_sat_addUnits] at hs
    funext i
    unfold padAssign restrictAssign
    split_ifs with h
    · rfl
    · have := hs.2 ⟨i.val, false⟩ (List.mem_map.2 ⟨i.val - N, List.mem_range.2 (by omega),
        by simp; omega⟩)
      simpa [Lit.eval, CNF.extend, i.isLt] using this.symm

  · intro α _
    funext i
    unfold restrictAssign padAssign
    simp

end Proved

/-- Padding keeps `VarsLt` (with the larger bound) and adds `d` occurrences. -/
theorem cons_pad_wf {N d : ℕ} {Γ : Constraints} (hΓ : Γ.VarsLt N) :
    (Γ.pad N d).VarsLt (N + d) ∧ (Γ.pad N d).occ = Γ.occ + d := by
  refine ⟨cons_varsLt_addUnits ⟨varsLt_mono (by omega) hΓ.1,
    fun a ha l hl => by have := hΓ.2 a ha l hl; omega⟩ ?_, ?_⟩
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have := List.mem_range.1 hi
    show N + i < N + d
    omega
  · unfold Constraints.pad
    rw [cons_occ_addUnits]
    simp

/-! ## `countReduce` -/

section CountReduce

variable (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (N : ℕ) (forms : List (List ℕ))
  (good : (List ℕ → ℕ) → Bool)

theorem cr_cons_eval (Γ : Constraints) (x : Lit) (xs : List Lit) :
    (countReduce N Γ forms good (x :: xs)).eval (withTape M ρ) =
      if good (M.evalQuery (DelOps.count N (Γ.addUnits [x]) forms)) then
        x :: (countReduce N (Γ.addUnits [x]) forms good xs).eval (withTape M ρ)
      else x.neg :: (countReduce N (Γ.addUnits [x.neg]) forms good xs).eval (withTape M ρ) := by
  have hd : (withTape M ρ).evalQuery (WithCoins.det (DelOps.count N (Γ.addUnits [x]) forms))
      = M.evalQuery (DelOps.count N (Γ.addUnits [x]) forms) := rfl
  simp only [countReduce, detQ, Prog.eval_bind, Prog.eval_lift, hd]
  split_ifs <;> simp [Prog.eval_bind, Prog.eval_pure]

theorem cr_cons_time (Γ : Constraints) (x : Lit) (xs : List Lit) :
    (countReduce N Γ forms good (x :: xs)).time (withTape M ρ) =
      M.cost (DelOps.count N (Γ.addUnits [x]) forms) +
      (if good (M.evalQuery (DelOps.count N (Γ.addUnits [x]) forms)) then
        (countReduce N (Γ.addUnits [x]) forms good xs).time (withTape M ρ)
      else (countReduce N (Γ.addUnits [x.neg]) forms good xs).time (withTape M ρ)) := by
  have hc : (withTape M ρ).cost (WithCoins.det (DelOps.count N (Γ.addUnits [x]) forms))
      = M.cost (DelOps.count N (Γ.addUnits [x]) forms) := rfl
  have hd : (withTape M ρ).evalQuery (WithCoins.det (DelOps.count N (Γ.addUnits [x]) forms))
      = M.evalQuery (DelOps.count N (Γ.addUnits [x]) forms) := rfl
  simp only [countReduce, detQ, Prog.time_bind, Prog.time_lift, Prog.eval_lift, hc, hd]
  split_ifs <;> simp [Prog.time_bind, Prog.time_pure]

/-- `countReduce` reads no tape. -/
theorem cr_tape (ρ' : Tape T) :
    ∀ (xs : List Lit) (Γ : Constraints),
      (countReduce N Γ forms good xs).eval (withTape M ρ) =
        (countReduce N Γ forms good xs).eval (withTape M ρ') := by
  intro xs
  induction xs with
  | nil => intro Γ; simp [countReduce]
  | cons x xs ih =>
    intro Γ
    rw [cr_cons_eval M ρ, cr_cons_eval M ρ']
    split_ifs <;> simp only [ih]

/-- The specification of `countReduce`: with a correct oracle and a test that
survives splitting, starting from a restriction that passes the test, it
returns one of `x`, `¬x` for each literal `x` in order, and the restriction
with all returned literals as unit clauses passes the test. -/
theorem cr_spec
    (hcorr : ∀ Γ : Constraints, Γ.VarsLt N → M.evalQuery (DelOps.count N Γ forms) = numV N Γ forms)
    (hgood : ∀ (Γ : Constraints) (x : Lit), Γ.VarsLt N → x.var < N →
      good (numV N Γ forms) = true →
      good (numV N (Γ.addUnits [x]) forms) = true ∨ good (numV N (Γ.addUnits [x.neg]) forms) = true) :
    ∀ (xs : List Lit) (Γ : Constraints), Γ.VarsLt N → (∀ x ∈ xs, x.var < N) →
      good (numV N Γ forms) = true →
      List.Forall₂ (fun x u => u = x ∨ u = x.neg) xs
          ((countReduce N Γ forms good xs).eval (withTape M ρ)) ∧
        good (numV N (Γ.addUnits ((countReduce N Γ forms good xs).eval (withTape M ρ))) forms)
          = true := by
  intro xs
  induction xs with
  | nil =>
    intro Γ hΓ _ hg
    refine ⟨by simp [countReduce], ?_⟩
    have : numV N (Γ.addUnits ((countReduce N Γ forms good []).eval (withTape M ρ))) forms =
        numV N Γ forms := by
      funext v
      refine numV_congr (fun β => ?_) forms v
      simp [countReduce, cons_sat_addUnits]
    rw [this]; exact hg
  | cons x xs ih =>
    intro Γ hΓ hxs hg
    have hxv : x.var < N := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, y.var < N := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have flat : ∀ (y : Lit) (us : List Lit),
        numV N ((Γ.addUnits [y]).addUnits us) forms = numV N (Γ.addUnits (y :: us)) forms := by
      intro y us
      funext v
      refine numV_congr (fun β => ?_) forms v
      simp only [cons_sat_addUnits, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
        forall_eq]
      tauto
    rw [cr_cons_eval]
    have hx1 : (Γ.addUnits [x]).VarsLt N := cons_varsLt_addUnits hΓ (by simpa using hxv)
    have hx2 : (Γ.addUnits [x.neg]).VarsLt N :=
      cons_varsLt_addUnits hΓ (fun l hl => by rw [List.mem_singleton] at hl; subst hl; exact hxv)
    by_cases hb : good (M.evalQuery (DelOps.count N (Γ.addUnits [x]) forms)) = true
    · rw [if_pos hb]
      rw [hcorr _ hx1] at hb
      obtain ⟨h1, h2⟩ := ih (Γ.addUnits [x]) hx1 hxs' hb
      exact ⟨List.Forall₂.cons (Or.inl rfl) h1, by rw [← flat]; exact h2⟩
    · rw [if_neg hb]
      rw [hcorr _ hx1] at hb
      have hb2 : good (numV N (Γ.addUnits [x.neg]) forms) = true := by
        rcases hgood Γ x hΓ hxv hg with h | h
        · exact absurd h hb
        · exact h
      obtain ⟨h1, h2⟩ := ih (Γ.addUnits [x.neg]) hx2 hxs' hb2
      exact ⟨List.Forall₂.cons (Or.inr rfl) h1, by rw [← flat]; exact h2⟩

/-- The cost of `countReduce`: one `count` query per literal, each on `Γ`
with at most `|xs|` unit clauses added. -/
theorem cr_time (Bs : ℝ) (hBs : 0 ≤ Bs) :
    ∀ (xs : List Lit) (Γ : Constraints), Γ.VarsLt N → (∀ x ∈ xs, x.var < N) →
      (∀ Γ' : Constraints, Γ'.VarsLt N → Γ'.occ ≤ Γ.occ + xs.length →
        Γ'.cls.length + Γ'.amo.length ≤ Γ.cls.length + Γ.amo.length + xs.length →
        (M.cost (DelOps.count N Γ' forms) : ℝ) ≤ Bs) →
      (((countReduce N Γ forms good xs).time (withTape M ρ) : ℕ) : ℝ) ≤ xs.length * Bs := by
  intro xs
  induction xs with
  | nil => intro Γ _ _ _; simp [countReduce]
  | cons x xs ih =>
    intro Γ hΓ hxs hcost
    have hxv : x.var < N := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, y.var < N := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hx1 : (Γ.addUnits [x]).VarsLt N := cons_varsLt_addUnits hΓ (by simpa using hxv)
    have hx2 : (Γ.addUnits [x.neg]).VarsLt N :=
      cons_varsLt_addUnits hΓ (fun l hl => by rw [List.mem_singleton] at hl; subst hl; exact hxv)
    have ho1 := cons_occ_addUnits Γ [x]
    have ho2 := cons_occ_addUnits Γ [x.neg]
    have hl1 := cons_len_addUnits Γ [x]
    have hl2 := cons_len_addUnits Γ [x.neg]
    have hc0 : ((M.cost (DelOps.count N (Γ.addUnits [x]) forms) : ℕ) : ℝ) ≤ Bs :=
      hcost _ hx1 (by rw [ho1]; simp) (by rw [hl1]; simp)
    rw [cr_cons_time]
    have hs : ((xs.length : ℝ) + 1) * Bs = (xs.length : ℝ) * Bs + Bs := by ring
    split_ifs
    · have := ih _ hx1 hxs' (fun Γ' w hl hn => hcost Γ' w (by rw [ho1] at hl; simp at hl ⊢; omega)
        (by rw [hl1] at hn; simp at hn ⊢; omega))
      simp only [List.length_cons]; push_cast; linarith
    · have := ih _ hx2 hxs' (fun Γ' w hl hn => hcost Γ' w (by rw [ho2] at hl; simp at hl ⊢; omega)
        (by rw [hl2] at hn; simp at hn ⊢; omega))
      simp only [List.length_cons]; push_cast; linarith

end CountReduce

end SubexpDeletion
