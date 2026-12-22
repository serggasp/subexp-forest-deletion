module

public import SubexpDeletion.Randomized

@[expose] public section

/-!
# Helpers for `itercomp_random`: tapes, probabilities and finsets

General facts used by `SubexpDeletion.Proofs.RandomizedMain`:

* elementary properties of `tapeProb` (bounds, monotonicity, complement,
  union bound, sum over the values of an `Option`-valued function);
* independence: two events depending on disjoint sets of tape columns
  (addresses) are independent (`rnd_indep`);
* `addr` and `readTape` facts;
* a uniform `T₀` for finitely many "eventually" statements;
* finset facts about the vertex sets `{v | v < i}` of iterative compression.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-! ## `tapeProb` basics -/

/-- The number of tapes is positive.
Proof idea: `Tape T` is a `Fintype` and is nonempty (the constant `0` tape,
`fun _ _ => 0`), so `Fintype.card_pos`; then cast with `Nat.cast_pos`. -/
theorem rnd_card_tape_pos (T : ℕ) : (0 : ℝ) < (Fintype.card (Tape T) : ℝ) := by
  have : Nonempty (Tape T) := ⟨fun _ _ => 0⟩
  exact_mod_cast Fintype.card_pos

/-- `tapeProb` is non-negative.
Proof idea: unfold `tapeProb`; a quotient of two casts of naturals,
`div_nonneg` with `Nat.cast_nonneg`. -/
theorem rnd_tapeProb_nonneg (T : ℕ) (P : Tape T → Prop) : 0 ≤ tapeProb T P := by
  unfold tapeProb
  positivity

-- proof of `rnd_tapeProb_le_one` by claude-haiku (fallback, compile round 2)
/-- `tapeProb` is at most one.
Proof idea: unfold `tapeProb`; `div_le_one (rnd_card_tape_pos T)`; the filter
has card at most `card univ = Fintype.card (Tape T)` (`Finset.card_filter_le`,
`Finset.card_univ`), cast with `Nat.cast_le`. -/
theorem rnd_tapeProb_le_one (T : ℕ) (P : Tape T → Prop) : tapeProb T P ≤ 1 := by
  classical
  unfold tapeProb
  rw [div_le_one (rnd_card_tape_pos T)]
  have h := Finset.card_filter_le (univ : Finset (Tape T)) P
  rw [Finset.card_univ] at h
  exact_mod_cast h

-- proof of `rnd_tapeProb_mono` by claude-haiku (fallback, compile round 1)
/-- Monotonicity of `tapeProb`.
Proof idea: unfold `tapeProb`; `div_le_div_of_nonneg_right` with the positive
denominator; the numerator inequality is `Finset.card_le_card` for
`Finset.monotone_filter_right` (or `filter_subset_filter`-style: an element of
the first filter satisfies `P`, hence `P'`). -/
theorem rnd_tapeProb_mono (T : ℕ) (P P' : Tape T → Prop) (h : ∀ ρ, P ρ → P' ρ) :
    tapeProb T P ≤ tapeProb T P' := by
  classical
  unfold tapeProb
  have hsub : (univ.filter P) ⊆ (univ.filter P') := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    exact h ρ hρ
  have hc : ((univ.filter P).card : ℝ) ≤ ((univ.filter P').card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  gcongr

-- proof of `rnd_tapeProb_of_false` by claude-haiku (fallback, compile round 1)
/-- An impossible event has probability `0`.
Proof idea: unfold `tapeProb`; the filter is empty (`Finset.filter_false_of_mem`
or `Finset.filter_eq_empty_iff`), so the numerator is `0`; `zero_div`. -/
theorem rnd_tapeProb_of_false (T : ℕ) (P : Tape T → Prop) (h : ∀ ρ, ¬ P ρ) :
    tapeProb T P = 0 := by
  classical
  unfold tapeProb
  have hf : (univ.filter P) = ∅ := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact h ρ
  rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]

-- proof of `rnd_tapeProb_of_true` by claude-haiku (fallback, compile round 2)
/-- A sure event has probability `1`.
Proof idea: unfold `tapeProb`; the filter is `univ` (`Finset.filter_true_of_mem`),
`Finset.card_univ`, and `div_self` with `(rnd_card_tape_pos T).ne'`. -/
theorem rnd_tapeProb_of_true (T : ℕ) (P : Tape T → Prop) (h : ∀ ρ, P ρ) :
    tapeProb T P = 1 := by
  classical
  unfold tapeProb
  have hf : (univ.filter P) = univ := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h ρ
  rw [hf, Finset.card_univ]
  exact div_self (rnd_card_tape_pos T).ne'

-- proof of `rnd_tapeProb_not` by claude-haiku (fallback, compile round 4)
/-- Complement rule.
Proof idea: `classical`; unfold `tapeProb`; `Finset.filter_card_add_filter_neg_card_eq_card`
gives `card (filter P) + card (filter ¬P) = card univ = Fintype.card (Tape T)`;
cast to `ℝ`, then `field_simp` with `(rnd_card_tape_pos T).ne'` and `linarith`. -/
theorem rnd_tapeProb_not (T : ℕ) (P : Tape T → Prop) :
    tapeProb T (fun ρ => ¬ P ρ) = 1 - tapeProb T P := by
  classical
  unfold tapeProb
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Tape T))) P
  rw [Finset.card_univ] at h
  have hc : ((univ.filter P).card : ℝ) + ((univ.filter (fun ρ => ¬ P ρ)).card : ℝ) = (Fintype.card (Tape T) : ℝ) := by
    exact_mod_cast h
  have hN := (rnd_card_tape_pos T).ne'
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, add_comm]
  convert hc

-- proof of `rnd_tapeProb_or_le` by claude-haiku (fallback, compile round 3)
/-- Union bound for two events.
Proof idea: `classical`; unfold `tapeProb`; `filter (P ∨ P') = filter P ∪ filter P'`
(`Finset.filter_or`), `Finset.card_union_le`, cast, and divide by the positive
denominator (`add_div`, `div_le_div_of_nonneg_right`). -/
theorem rnd_tapeProb_or_le (T : ℕ) (P P' : Tape T → Prop) :
    tapeProb T (fun ρ => P ρ ∨ P' ρ) ≤ tapeProb T P + tapeProb T P' := by
  classical
  unfold tapeProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (rnd_card_tape_pos T).le
  rw [← Nat.cast_add, Nat.cast_le]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro ρ hρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hρ ⊢
  exact hρ

-- proof of `rnd_tapeProb_exists_le` by claude-haiku (fallback, compile round 3)
/-- Union bound over a finite type.
Proof idea: `classical`; unfold `tapeProb`; the filter of `∃ b, P b ρ` is contained
in `univ.biUnion (fun b => univ.filter (P b))`, so its card is at most
`∑ b, card (filter (P b))` (`Finset.card_le_card`, `Finset.card_biUnion_le`);
cast (`Nat.cast_sum`) and use `Finset.sum_div`. -/
theorem rnd_tapeProb_exists_le (T : ℕ) {β : Type} [Fintype β] (P : β → Tape T → Prop) :
    tapeProb T (fun ρ => ∃ b, P b ρ) ≤ ∑ b, tapeProb T (P b) := by
  classical
  simp only [tapeProb]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (rnd_card_tape_pos T).le
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro ρ hρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
  obtain ⟨b, hb⟩ := hρ
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨b, hb⟩

-- proof of `rnd_sum_tapeProb_some_le` by claude-haiku (fallback, compile round 4)
/-- The events `g ρ = some b`, `b : β`, are disjoint, so their probabilities
sum to at most one.
Proof idea: `classical`; unfold `tapeProb`, pull out the denominator
(`← Finset.sum_div`, `div_le_one (rnd_card_tape_pos T)`), push the cast
(`← Nat.cast_sum`, `Nat.cast_le`). The sets `univ.filter (g · = some b)` are
pairwise disjoint, so `∑ b, card = card (univ.biUnion ...)`
(`Finset.card_biUnion`) `≤ card univ`. Alternatively
`Finset.card_eq_sum_card_fiberwise` applied to `g` mapping into `univ : Finset (Option β)`
and `Fintype.sum_option`. -/
theorem rnd_sum_tapeProb_some_le (T : ℕ) {β : Type} [Fintype β] (g : Tape T → Option β) :
    ∑ b, tapeProb T (fun ρ => g ρ = some b) ≤ 1 := by
  classical
  simp only [tapeProb]
  have hdisj : ∀ x ∈ (univ : Finset β), ∀ y ∈ (univ : Finset β), x ≠ y →
      Disjoint (univ.filter (fun ρ => g ρ = some x)) (univ.filter (fun ρ => g ρ = some y)) := by
    intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hxy (Option.some.inj (h1.symm.trans h2))
  have e := Finset.card_biUnion (s := univ) (t := fun b => univ.filter (fun ρ => g ρ = some b)) hdisj
  have hle : (univ.biUnion (fun b => univ.filter (fun ρ => g ρ = some b))).card ≤ Fintype.card (Tape T) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hcard : ∑ b, (univ.filter (fun ρ => g ρ = some b)).card ≤ Fintype.card (Tape T) := by
    rw [← e]
    exact hle
  rw [← Finset.sum_div, div_le_one (rnd_card_tape_pos T), ← Nat.cast_sum, Nat.cast_le]
  convert hcard

-- proof of `rnd_none_le_of_ge` by claude-haiku (fallback, compile round 1)
/-- From a lower bound on success to an upper bound on failure.
Proof idea: `tapeProb T (fun ρ => g ρ ≠ none) = 1 - tapeProb T (fun ρ => g ρ = none)`
by `rnd_tapeProb_not` (`≠` is `¬ (· = ·)`, use `show` or `Ne`); then `linarith`. -/
theorem rnd_none_le_of_ge (T : ℕ) {β : Type} (g : Tape T → Option β) (ε : ℝ)
    (h : 1 - ε ≤ tapeProb T (fun ρ => g ρ ≠ none)) :
    tapeProb T (fun ρ => g ρ = none) ≤ ε := by
  have h2 : tapeProb T (fun ρ => g ρ ≠ none) = 1 - tapeProb T (fun ρ => g ρ = none) :=
    rnd_tapeProb_not T (fun ρ => g ρ = none)
  linarith

-- proof of `rnd_ne_none_ge` by claude-haiku (fallback, compile round 1)
/-- From an upper bound on failure to a lower bound on success.
Proof idea: as `rnd_none_le_of_ge`: `rnd_tapeProb_not` and `linarith`. -/
theorem rnd_ne_none_ge (T : ℕ) {β : Type} (g : Tape T → Option β) (ε : ℝ)
    (h : tapeProb T (fun ρ => g ρ = none) ≤ ε) :
    1 - ε ≤ tapeProb T (fun ρ => g ρ ≠ none) := by
  have h2 : tapeProb T (fun ρ => g ρ ≠ none) = 1 - tapeProb T (fun ρ => g ρ = none) :=
    rnd_tapeProb_not T (fun ρ => g ρ = none)
  linarith

/-! ## Independence of events on disjoint tape columns

A tape `ρ : Tape T` is a function of the address `p : Fin T`; the column
`ρ p` holds the cells of all ranges at address `p`. Mixing two tapes
column-wise along a predicate `C` on addresses gives a bijection
`A × B ≃ (A ∩ B) × Tape T` when `A` depends only on the columns outside `C`
and `B` only on the columns in `C`. -/

/-- The mixed tape agrees with `σ` on the columns in `C`.
Proof idea: `simp [hp]` (the `if` takes its `then` branch). -/
theorem rnd_mix_of_mem {T : ℕ} (C : ℕ → Prop) [DecidablePred C] (ρ σ : Tape T)
    (p : Fin T) (hp : C p.val) :
    (fun q : Fin T => if C q.val then σ q else ρ q) p = σ p := by
  simp [hp]

/-- The mixed tape agrees with `ρ` on the columns outside `C`.
Proof idea: `simp [hp]`. -/
theorem rnd_mix_of_not_mem {T : ℕ} (C : ℕ → Prop) [DecidablePred C] (ρ σ : Tape T)
    (p : Fin T) (hp : ¬ C p.val) :
    (fun q : Fin T => if C q.val then σ q else ρ q) p = ρ p := by
  simp [hp]

/-- Mixing twice gives back the original pair (the mixing map on pairs is an
involution).
Proof idea: `funext q`; `by_cases C q.val <;> simp [*]`. -/
theorem rnd_mix_mix {T : ℕ} (C : ℕ → Prop) [DecidablePred C] (ρ σ : Tape T) :
    (fun q : Fin T => if C q.val then
        (fun q' : Fin T => if C q'.val then ρ q' else σ q') q
      else (fun q' : Fin T => if C q'.val then σ q' else ρ q') q) = ρ := by
  funext q
  by_cases h : C q.val <;> simp [h]

open Classical in
/-- Counting form of independence: `|A| · |B| = |A ∩ B| · |Tape T|`.
Proof idea: both sides are cards of products (`Finset.card_product`):
`(filter A) ×ˢ (filter B)` and `(filter (A ∧ B)) ×ˢ univ`. Use
`Finset.card_nbij'` with the map `(ρ, σ) ↦ (mix ρ σ, mix σ ρ)` in both
directions, where `mix ρ σ = fun q => if C q.val then σ q else ρ q`.
* `(ρ, σ) ∈ A × B ↦ (mix ρ σ, mix σ ρ)`: `mix ρ σ` agrees with `ρ` off `C`
  (`rnd_mix_of_not_mem`), so `A` by `hA`; it agrees with `σ` on `C`
  (`rnd_mix_of_mem`), so `B` by `hB`.
* `(τ, τ') ∈ (A ∩ B) × univ ↦ (mix τ τ', mix τ' τ)`: `mix τ τ'`
  agrees with `τ` off `C`, so `A`; `mix τ' τ` agrees with `τ` on `C`, so `B`.
* The two maps are mutually inverse by `rnd_mix_mix` (and its symmetric
  instance); use `Prod.ext`. -/
theorem rnd_indep_card {T : ℕ} (C : ℕ → Prop) (A B : Tape T → Prop)
    (hA : ∀ ρ ρ' : Tape T, (∀ p : Fin T, ¬ C p.val → ρ p = ρ' p) → (A ρ ↔ A ρ'))
    (hB : ∀ ρ ρ' : Tape T, (∀ p : Fin T, C p.val → ρ p = ρ' p) → (B ρ ↔ B ρ')) :
    (univ.filter A).card * (univ.filter B).card =
      (univ.filter (fun ρ => A ρ ∧ B ρ)).card * Fintype.card (Tape T) := by
  rw [← card_product, ← card_univ, ← card_product]
  let mix : Tape T → Tape T → Tape T := fun ρ σ q => if C q.val then σ q else ρ q
  have h1 : ∀ ρ σ : Tape T, ∀ p : Fin T, ¬ C p.val → mix ρ σ p = ρ p := by
    intro ρ σ p hp; simp [mix, hp]
  have h2 : ∀ ρ σ : Tape T, ∀ p : Fin T, C p.val → mix ρ σ p = σ p := by
    intro ρ σ p hp; simp [mix, hp]
  have hmm : ∀ ρ σ : Tape T, mix (mix ρ σ) (mix σ ρ) = ρ := by
    intro ρ σ; funext q; by_cases h : C q.val <;> simp [mix, h]
  apply Finset.card_nbij' (fun x => (mix x.1 x.2, mix x.2 x.1)) (fun x => (mix x.1 x.2, mix x.2 x.1))
  · intro x hx
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq] at hx
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true]
    exact ⟨(hA _ _ (h1 x.1 x.2)).2 hx.1, (hB _ _ (h2 x.1 x.2)).2 hx.2⟩
  · intro x hx
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true] at hx
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨(hA _ _ (h1 x.1 x.2)).2 hx.1, (hB _ _ ?_).2 hx.2⟩
    intro p hp; simp [mix, hp]
  · intro x _; simp only; rw [hmm, hmm]
  · intro x _; simp only; rw [hmm, hmm]

-- proof of `rnd_indep` by claude-haiku (fallback, compile round 2)
/-- Independence: an event `A` depending only on the columns outside `C` and an
event `B` depending only on the columns in `C` are independent.
Proof idea: unfold `tapeProb`; with `N = Fintype.card (Tape T) > 0`
(`rnd_card_tape_pos`), the claim `a∩b / N = (a / N) * (b / N)` follows from
`a * b = a∩b * N` (`rnd_indep_card`, cast to `ℝ` with `Nat.cast_mul`) by
`field_simp` and `linarith`/`nlinarith`, or `rw [div_mul_div_comm, eq_div_iff]`. -/
theorem rnd_indep {T : ℕ} (C : ℕ → Prop) (A B : Tape T → Prop)
    (hA : ∀ ρ ρ' : Tape T, (∀ p : Fin T, ¬ C p.val → ρ p = ρ' p) → (A ρ ↔ A ρ'))
    (hB : ∀ ρ ρ' : Tape T, (∀ p : Fin T, C p.val → ρ p = ρ' p) → (B ρ ↔ B ρ')) :
    tapeProb T (fun ρ => A ρ ∧ B ρ) = tapeProb T A * tapeProb T B := by
  unfold tapeProb
  have key := congrArg (Nat.cast : ℕ → ℝ) (rnd_indep_card C A B hA hB)
  push_cast at key
  have hN := (rnd_card_tape_pos T).ne'
  rw [div_mul_div_comm, div_eq_div_iff hN (mul_ne_zero hN hN), ← mul_assoc]
  refine Eq.trans ?_ (congrArg (· * (Fintype.card (Tape T) : ℝ)) key.symm)
  congr!

/-! ## Addresses and reading the tape -/

/-- Unfolding `addr` on a cons. -/
theorem rnd_addr_cons (a : ℕ) (l : List ℕ) : addr (a :: l) = Nat.pair a (addr l) + 1 := rfl

-- proof of `rnd_addr_head_inj` by claude-haiku (fallback, compile round 1)
/-- The first entry of the list is determined by the address.
Proof idea: rewrite with `rnd_addr_cons`; `Nat.add_right_cancel` gives
`Nat.pair i (addr l) = Nat.pair j (addr l')`; apply `congrArg Nat.unpair`
and `Nat.unpair_pair`, then take `.1` (`Prod.mk.inj`). -/
theorem rnd_addr_head_inj {i j : ℕ} {l l' : List ℕ} (h : addr (i :: l) = addr (j :: l')) :
    i = j := by
  have e1 : addr (i :: l) = Nat.pair i (addr l) + 1 := rfl
  have e2 : addr (j :: l') = Nat.pair j (addr l') + 1 := rfl
  rw [e1, e2] at h
  have h3 := Nat.add_right_cancel h
  have h4 := congrArg Nat.unpair h3
  rw [Nat.unpair_pair, Nat.unpair_pair] at h4
  simpa using congrArg Prod.fst h4

-- proof of `rnd_readTape_congr` by claude-haiku (fallback, compile round 1)
/-- Two tapes with the same column at address `p` (if `p < T`) answer every
draw at `p` alike.
Proof idea: unfold `readTape`; `split_ifs with h` (or `by_cases h : p < T ∧ n < T`);
in the inside case rewrite with `hcol h.1`; otherwise both are `0`. -/
theorem rnd_readTape_congr {T : ℕ} (ρ ρ' : Tape T) (p n : ℕ)
    (hcol : ∀ hp : p < T, ρ ⟨p, hp⟩ = ρ' ⟨p, hp⟩) : readTape ρ p n = readTape ρ' p n := by
  unfold readTape
  split_ifs with hh
  · exact congrFun (hcol hh.1) ⟨n, hh.2⟩
  · rfl

/-! ## A uniform threshold -/

/-- Finitely many "for all long enough tapes" statements hold simultaneously
for all long enough tapes.
Proof idea: each `h a` is `∀ᶠ T in Filter.atTop, P a T` (`Filter.eventually_atTop.2`);
`Filter.eventually_all.2` combines them (finite index); `Filter.eventually_atTop.1`
gives the threshold. -/
theorem rnd_uniform_T0 {α : Type} [Finite α] (P : α → ℕ → Prop)
    (h : ∀ a, ∃ T₀, ∀ T ≥ T₀, P a T) : ∃ T₀, ∀ T ≥ T₀, ∀ a, P a T := by
  have h' : ∀ᶠ T in Filter.atTop, ∀ a, P a T :=
    Filter.eventually_all.2 (fun a => Filter.eventually_atTop.2 (h a))
  exact Filter.eventually_atTop.1 h'

/-! ## Arithmetic -/

-- proof of `rnd_n_mul_eps_le` by claude-haiku (fallback, compile round 1)
/-- `n · 1/(3n) ≤ 1/3` in `ℝ`, also for `n = 0`.
Proof idea: `rcases Nat.eq_zero_or_pos n`; for `n = 0` `simp`; otherwise
`(n : ℝ) > 0`, `field_simp` and `le_of_eq`/`ring_nf`. -/
theorem rnd_n_mul_eps_le (n : ℕ) : (n : ℝ) * (1 / (3 * (n : ℝ))) ≤ 1 / 3 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    norm_num
  · have hn : (0:ℝ) < n := by exact_mod_cast h
    have e : (n:ℝ) * (1 / (3 * (n:ℝ))) = 1 / 3 := by
      rw [mul_one_div, div_eq_iff (mul_pos (by norm_num) hn).ne']
      ring
    exact e.le

/-! ## Vertex sets `{v | v < i}` -/

/-- No vertex has value below `0`.
Proof idea: `Finset.filter_false_of_mem` / `simp`. -/
theorem rnd_filter_lt_zero (m : ℕ) : univ.filter (fun v : Fin m => v.val < 0) = ∅ := by
  simp

-- proof of `rnd_filter_lt_self` by claude-haiku (fallback, compile round 1)
/-- Every vertex of `Fin m` has value below `m`.
Proof idea: `Finset.filter_true_of_mem` with `Fin.isLt`. -/
theorem rnd_filter_lt_self (m : ℕ) : univ.filter (fun v : Fin m => v.val < m) = univ := by
  exact Finset.filter_true_of_mem (fun v _ => v.isLt)

-- proof of `rnd_card_filter_eq_le` by claude-haiku (fallback, compile round 1)
/-- At most one vertex has value `i`.
Proof idea: `Finset.card_le_one.2`: two members `a b` have `a.val = i = b.val`,
so `a = b` by `Fin.ext`. -/
theorem rnd_card_filter_eq_le (m i : ℕ) :
    (univ.filter (fun v : Fin m => v.val = i)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact Fin.ext (ha.trans hb.symm)

-- proof of `rnd_card_union_le` by claude-haiku (fallback, compile round 1)
/-- Adding the vertex `i` increases the size by at most one.
Proof idea: `Finset.card_union_le` and `rnd_card_filter_eq_le`; `omega`. -/
theorem rnd_card_union_le (m i k : ℕ) (S : Finset (Fin m)) (hS : S.card ≤ k) :
    (S ∪ univ.filter (fun v : Fin m => v.val = i)).card ≤ k + 1 := by
  have h1 := Finset.card_union_le S (univ.filter (fun v : Fin m => v.val = i))
  have h2 := rnd_card_filter_eq_le m i
  omega

-- proof of `rnd_union_subset_succ` by claude-haiku (fallback, compile round 1)
/-- If `S ⊆ {v < i}` then `S ∪ {i} ⊆ {v < i + 1}`.
Proof idea: `intro v hv`; `simp only [mem_union, mem_filter, mem_univ, true_and]` at `hv ⊢`;
in the left case `hS hv` gives `v.val < i`; in the right case `v.val = i`;
`omega` in both cases. -/
theorem rnd_union_subset_succ (m i : ℕ) (S : Finset (Fin m))
    (hS : S ⊆ univ.filter (fun v : Fin m => v.val < i)) :
    S ∪ univ.filter (fun v : Fin m => v.val = i) ⊆
      univ.filter (fun v : Fin m => v.val < i + 1) := by
  intro v hv
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with hv | hv
  · have h5 := hS hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h5
    omega
  · omega

-- proof of `rnd_sdiff_succ_subset` by claude-haiku (fallback, compile round 1)
/-- `{v < i + 1} \ (S ∪ {i}) ⊆ {v < i} \ S`.
Proof idea: `intro v hv`; `simp only [mem_sdiff, mem_union, mem_filter, mem_univ,
true_and, not_or] at hv ⊢`; from `v.val < i + 1` and `v.val ≠ i` get `v.val < i`
by `omega`; `v ∉ S` is a conjunct. -/
theorem rnd_sdiff_succ_subset (m i : ℕ) (S : Finset (Fin m)) :
    univ.filter (fun v : Fin m => v.val < i + 1) \ (S ∪ univ.filter (fun v : Fin m => v.val = i)) ⊆
      univ.filter (fun v : Fin m => v.val < i) \ S := by
  intro v hv
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv ⊢
  obtain ⟨h1, h2, h3⟩ := hv
  exact ⟨by omega, h2⟩

-- proof of `rnd_filter_lt_mono` by claude-haiku (fallback, compile round 1)
/-- `{v < i} ⊆ {v < i + 1}`.
Proof idea: `Finset.monotone_filter_right` or `intro v; simp; omega`. -/
theorem rnd_filter_lt_mono (m i : ℕ) :
    univ.filter (fun v : Fin m => v.val < i) ⊆ univ.filter (fun v : Fin m => v.val < i + 1) := by
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  omega

end SubexpDeletion
