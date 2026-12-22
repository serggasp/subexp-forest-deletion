module

public import SubexpDeletion.AFD
public import SubexpDeletion.Subdivide
public import SubexpDeletion.Proofs.AfdTrialMain
public import SubexpDeletion.Proofs.AfdCountMain
public import SubexpDeletion.Proofs.ShorteningMain
public import SubexpDeletion.Proofs.FamilyMain
public import SubexpDeletion.Proofs.Amplification
public import SubexpDeletion.Proofs.PdExponent
public import SubexpDeletion.Proofs.RandomizedHelpers

@[expose] public section

/-!
# `thm:afd` (`afd_correct_and_time`): general facts

General facts used by `SubexpDeletion/Proofs/AfdAlgMain.lean` (prefix `afa`):

* `firstSome`: evaluation and cost;
* tapes: independence of the cells below a fixed address prefix from the
  others, the uniform distribution of finitely many cells, repeated
  independent attempts (`afa_firstSome_range_prob`) and conditioning on the
  outcome of a first stage (`afa_cond_prob`);
* graph facts: excess as a sum over components, forests are the sets of
  excess `≤ 0`, and every vertex set `X` has a feedback vertex set of size at
  most `ex(G[X])` (`afa_fvs_le_excess`), via edge subgraphs `afaSub`;
* renumbering a vertex set (`MGraph.toGraph`, `toLocal`, `fromLocal`)
  preserves the excess;
* counting: the size of `F(G, B)`, of a family hit by a small set, and of
  `G'`;
* real analysis: `s(x)`, the number of trials and `2^{2 log₂ q} = q²`.

Reused from the imports (do not restate):
* `MGraph.excess_nonneg`, `MGraph.markers_exists`, `MGraph.famInPi_mono`,
  `MGraph.famCompEdges_eq`, `MGraph.famInPi_comp_bound`, `MGraph.famExcess_mono`,
  `MGraph.famSub_*`, `MGraph.famSum_card_comps`, `MGraph.famSum_edges_comps`,
  `MGraph.famComps_cover`, `MGraph.famComps_disj`, `MGraph.famExcess_conn`,
  `MGraph.famComp_conn`, `MGraph.famInPi_emb`, `MGraph.famReach_mono`,
  `MGraph.famOutComps_bound`, `MGraph.famMem_outComps`;
* `rtr_card_indep`, `rtr_card_cell`, `rtr_addr_injective`, `rtr_le_tapeProb`
  (`Proofs/RandomizedTrial.lean`); `rnd_tapeProb_*`, `rnd_uniform_T0`,
  `rnd_ne_none_ge`, `rnd_none_le_of_ge` (`Proofs/RandomizedHelpers.lean`);
* `amplification`, `aft_afdQ_ge`.
-/

open Finset Algolean.Algorithms Cslib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-! ## `firstSome` -/

section FirstSome

universe v

variable {Q : Type → Type v} {α β : Type}

/-- `firstSome` returns `none` iff every call returns `none`. -/
theorem afa_firstSome_eval_none_iff (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α)) :
    (firstSome l f).eval M = none ↔ ∀ b ∈ l, (f b).eval M = none := by
  induction l with
  | nil => simp [firstSome]
  | cons b bs ih =>
    simp only [firstSome, Prog.eval_bind]
    cases h : (f b).eval M with
    | none => simp [h, ih]
    | some a => simp [h]

/-- A `some` answer of `firstSome` is the answer of one of the calls. -/
theorem afa_firstSome_eval_some (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α))
    (a : α) (h : (firstSome l f).eval M = some a) : ∃ b ∈ l, (f b).eval M = some a := by
  induction l with
  | nil => simp [firstSome] at h
  | cons b bs ih =>
    simp only [firstSome, Prog.eval_bind] at h
    cases hb : (f b).eval M with
    | none =>
      rw [hb] at h
      obtain ⟨b', hb', h'⟩ := ih h
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩
    | some a' =>
      rw [hb] at h
      simp only [Prog.eval_pure] at h
      exact ⟨b, List.mem_cons_self, by rw [hb, h]⟩

/-- If one call returns `some`, so does `firstSome`. -/
theorem afa_firstSome_ne_none (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α))
    (b : β) (hb : b ∈ l) (h : (f b).eval M ≠ none) : (firstSome l f).eval M ≠ none := by
  intro h'
  exact h ((afa_firstSome_eval_none_iff M l f).1 h' b hb)

/-- The cost of `firstSome` is at most the total cost of all calls. -/
theorem afa_firstSome_time_le (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α)) :
    (firstSome l f).time M ≤ (l.map (fun b => (f b).time M)).sum := by
  induction l with
  | nil => simp [firstSome]
  | cons b bs ih =>
    simp only [firstSome, Prog.time_bind, List.map_cons, List.sum_cons]
    cases h : (f b).eval M with
    | none => simp only; omega
    | some a => simp

/-- With a uniform bound `c` on the cost of every call, `firstSome` costs at
most `|l| · c`. -/
theorem afa_firstSome_time_le_mul (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α))
    (c : ℝ) (hc : ∀ b ∈ l, (((f b).time M : ℕ) : ℝ) ≤ c) :
    (((firstSome l f).time M : ℕ) : ℝ) ≤ l.length * c := by
  have h1 := afa_firstSome_time_le M l f
  have h2 : (((l.map (fun b => (f b).time M)).sum : ℕ) : ℝ) ≤ l.length * c := by
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_succ]
      have := hc b List.mem_cons_self
      have := ih (fun b' hb' => hc b' (List.mem_cons_of_mem _ hb'))
        (afa_firstSome_time_le M bs f)
      linarith
  exact le_trans (by exact_mod_cast h1) h2

end FirstSome

/-! ## Tapes and probabilities -/

section Tapes

-- proof of `afa_indep_prefix` by claude-haiku (fallback, compile round 3)
/-- Two events, one reading only the cells at the addresses
`addr (pre ++ i :: l)` and one reading only the other cells, are independent.
Proof: `rtr_card_indep` with `s = (range T).filter (∃ l, · = addr (pre ++ i :: l))`
(classical), the prefix event as `E₁` and the other as `E₂`: an address
`addr (pre ++ i :: l) ≥ T` reads `0` on every tape (`readTape`), so agreement
on `s` gives agreement on all prefix addresses; an address outside `s` that is
`< T` is not a prefix address. Then divide by `Fintype.card (Tape T)`
(`tapeProb`, `rtr_card_tape_pos`, `field_simp`). -/
theorem afa_indep_prefix {T : ℕ} (pre : List ℕ) (i : ℕ) (E₁ E₂ : Tape T → Prop)
    (h₁ : ∀ ρ ρ' : Tape T, (∀ p n, (∀ l, p ≠ addr (pre ++ i :: l)) →
      readTape ρ p n = readTape ρ' p n) → (E₁ ρ ↔ E₁ ρ'))
    (h₂ : ∀ ρ ρ' : Tape T, (∀ l n, readTape ρ (addr (pre ++ i :: l)) n =
      readTape ρ' (addr (pre ++ i :: l)) n) → (E₂ ρ ↔ E₂ ρ')) :
    tapeProb T (fun ρ => E₁ ρ ∧ E₂ ρ) = tapeProb T E₁ * tapeProb T E₂ := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ,
      s = (Finset.range T).filter (fun p => ∃ l : List ℕ, addr (pre ++ i :: l) = p) :=
    ⟨_, rfl⟩
  have hmem : ∀ p, p ∈ s ↔ p < T ∧ ∃ l : List ℕ, addr (pre ++ i :: l) = p := by
    intro p
    rw [hs, Finset.mem_filter, Finset.mem_range]
  have hA : ∀ ρ ρ' : Tape T, (∀ p ∈ s, ∀ n, readTape ρ p n = readTape ρ' p n) →
      (E₂ ρ ↔ E₂ ρ') := by
    intro ρ ρ' hag
    apply h₂
    intro l n
    by_cases hlt : addr (pre ++ i :: l) < T
    · exact hag _ ((hmem _).2 ⟨hlt, l, rfl⟩) n
    · have hnot : ¬ (addr (pre ++ i :: l) < T ∧ n < T) := fun h => hlt h.1
      unfold readTape
      rw [dif_neg hnot, dif_neg hnot]
  have hB : ∀ ρ ρ' : Tape T, (∀ p, p ∉ s → ∀ n, readTape ρ p n = readTape ρ' p n) →
      (E₁ ρ ↔ E₁ ρ') := by
    intro ρ ρ' hag
    apply h₁
    intro p n hp
    refine hag p (fun hm => ?_) n
    obtain ⟨_, l, hl⟩ := (hmem p).1 hm
    exact hp l hl.symm
  have key := rtr_card_indep s E₂ E₁ hA hB
  have hpos : (0 : ℝ) < (Fintype.card (Tape T) : ℝ) := by
    exact_mod_cast rtr_card_tape_pos T
  have key2 : (univ.filter (fun ρ => E₁ ρ ∧ E₂ ρ)).card * Fintype.card (Tape T) =
      (univ.filter E₂).card * (univ.filter E₁).card := by
    convert key using 3 <;> (ext ρ; simp [and_comm])
  have key3 : ((univ.filter (fun ρ => E₁ ρ ∧ E₂ ρ)).card : ℝ) * (Fintype.card (Tape T) : ℝ) =
      ((univ.filter E₂).card : ℝ) * ((univ.filter E₁).card : ℝ) := by
    exact_mod_cast key2
  have key4 : ((univ.filter (fun ρ => E₁ ρ ∧ E₂ ρ)).card : ℝ) *
      ((Fintype.card (Tape T) : ℝ) * (Fintype.card (Tape T) : ℝ)) =
      ((univ.filter E₁).card : ℝ) * ((univ.filter E₂).card : ℝ) * (Fintype.card (Tape T) : ℝ) := by
    linear_combination (Fintype.card (Tape T) : ℝ) * key3
  unfold tapeProb
  rw [div_mul_div_comm, div_eq_div_iff (ne_of_gt hpos) (mul_pos hpos hpos).ne']
  convert key4

/-- Addresses with different entries after a common prefix differ.
Proof: `rtr_addr_injective` gives `pre ++ i :: l = pre ++ j :: l'`;
`List.append_cancel_left` and `List.cons.inj`. -/
theorem afa_addr_prefix_ne (pre : List ℕ) {i j : ℕ} (hij : i ≠ j) (l l' : List ℕ) :
    addr (pre ++ i :: l) ≠ addr (pre ++ j :: l') := by
  intro h
  have h2 := rtr_addr_injective h
  have h3 := List.append_cancel_left h2
  exact hij (List.cons.inj h3).1

-- proof of `afa_allNone_prob` by claude-haiku (fallback, compile round 2)
/-- The event "all of `f 0, …, f (N-1)` return `none`" has probability at most
`(1 - p)^N` when each `f i` reads only the cells `addr (pre ++ i :: _)` and
returns a `some` with probability at least `p`.
Proof: induction on `N`. `N = 0`: `rnd_tapeProb_le_one`. Step: the event for
`N + 1` is `E₁ ∧ E₂` with `E₁` the event for `N` and `E₂ = (f N = none)`;
`afa_indep_prefix pre N` (`E₁` reads only addresses `addr (pre ++ i :: l)`
with `i < N`, which are not of the form `addr (pre ++ N :: _)` by
`afa_addr_prefix_ne`; `E₂` by `hloc`). `tapeProb (f N = none) ≤ 1 - p` by
`rnd_tapeProb_not` and `hprob`; multiply the bounds (`mul_le_mul`,
`rnd_tapeProb_nonneg`). -/
theorem afa_allNone_prob (M : Model DelOps ℕ) {α : Type} (pre : List ℕ)
    (f : ℕ → Prog (WithCoins DelOps) (Option α)) (T N : ℕ) (p : ℝ) (hp1 : p ≤ 1)
    (hloc : ∀ i (ρ ρ' : Tape T), (∀ l n, readTape ρ (addr (pre ++ i :: l)) n =
      readTape ρ' (addr (pre ++ i :: l)) n) →
      (f i).eval (withTape M ρ) = (f i).eval (withTape M ρ'))
    (hprob : ∀ i < N, p ≤ tapeProb T (fun ρ => (f i).eval (withTape M ρ) ≠ none)) :
    tapeProb T (fun ρ => ∀ i < N, (f i).eval (withTape M ρ) = none) ≤ (1 - p) ^ N := by
  suffices H : ∀ k : ℕ, (∀ i < k, p ≤ tapeProb T (fun ρ : Tape T => (f i).eval (withTape M ρ) ≠ none)) →
      tapeProb T (fun ρ : Tape T => ∀ i < k, (f i).eval (withTape M ρ) = none) ≤ (1 - p) ^ k by
    exact H N hprob
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero]
    exact rnd_tapeProb_le_one T _
  | succ k ih =>
    intro hp
    have ih' := ih (fun i hi => hp i (by omega))
    have hfun : (fun ρ : Tape T => ∀ i < k + 1, (f i).eval (withTape M ρ) = none) =
        (fun ρ : Tape T => (∀ i < k, (f i).eval (withTape M ρ) = none) ∧
          (f k).eval (withTape M ρ) = none) := by
      funext ρ
      apply propext
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact h1 i h
        · rw [h]; exact h2
    have h₁ : ∀ ρ ρ' : Tape T, (∀ p' n, (∀ l, p' ≠ addr (pre ++ k :: l)) →
        readTape ρ p' n = readTape ρ' p' n) →
        ((∀ i < k, (f i).eval (withTape M ρ) = none) ↔
          (∀ i < k, (f i).eval (withTape M ρ') = none)) := by
      intro ρ ρ' hag
      have hagi : ∀ i < k, ∀ l n, readTape ρ (addr (pre ++ i :: l)) n =
          readTape ρ' (addr (pre ++ i :: l)) n := fun i hi l n =>
        hag _ n (fun l'' => afa_addr_prefix_ne pre (by omega) l l'')
      exact forall_congr' fun i => imp_congr_right fun hi => by
        rw [hloc i ρ ρ' (hagi i hi)]
    have h₂ : ∀ ρ ρ' : Tape T, (∀ l n, readTape ρ (addr (pre ++ k :: l)) n =
        readTape ρ' (addr (pre ++ k :: l)) n) →
        ((f k).eval (withTape M ρ) = none ↔ (f k).eval (withTape M ρ') = none) := by
      intro ρ ρ' hag
      rw [hloc k ρ ρ' hag]
    have hind := afa_indep_prefix pre k (fun ρ : Tape T => ∀ i < k, (f i).eval (withTape M ρ) = none)
      (fun ρ : Tape T => (f k).eval (withTape M ρ) = none) h₁ h₂
    have hind' : tapeProb T (fun ρ : Tape T => (∀ i < k, (f i).eval (withTape M ρ) = none) ∧
        (f k).eval (withTape M ρ) = none) =
        tapeProb T (fun ρ : Tape T => ∀ i < k, (f i).eval (withTape M ρ) = none) *
          tapeProb T (fun ρ : Tape T => (f k).eval (withTape M ρ) = none) := hind
    have hc : tapeProb T (fun ρ : Tape T => (f k).eval (withTape M ρ) = none) =
        1 - tapeProb T (fun ρ : Tape T => (f k).eval (withTape M ρ) ≠ none) := by
      rw [← rnd_tapeProb_not T (fun ρ : Tape T => (f k).eval (withTape M ρ) ≠ none)]
      congr 1
      funext ρ
      simp
    have hE2 : tapeProb T (fun ρ : Tape T => (f k).eval (withTape M ρ) = none) ≤ 1 - p := by
      have := hp k (by omega)
      rw [hc]
      linarith
    rw [hfun, hind']
    exact le_trans (mul_le_mul ih' hE2 (rnd_tapeProb_nonneg _ _)
      (pow_nonneg (sub_nonneg.2 hp1) k)) (le_of_eq (by ring))

-- proof of `afa_firstSome_range_prob` by claude-haiku (fallback, compile round 1)
/-- Independent repetitions: if `f i` reads only the cells `addr (pre ++ i :: _)`
and succeeds with probability at least `p`, then `firstSome (range N) f`
succeeds with probability at least `1 - (1 - p)^N`.
Proof: `afa_firstSome_eval_none_iff` and `List.mem_range` turn
`firstSome … = none` into `∀ i < N, f i = none`; `afa_allNone_prob`; then
`rnd_ne_none_ge`. -/
theorem afa_firstSome_range_prob (M : Model DelOps ℕ) {α : Type} (pre : List ℕ)
    (f : ℕ → Prog (WithCoins DelOps) (Option α)) (T N : ℕ) (p : ℝ) (hp1 : p ≤ 1)
    (hloc : ∀ i (ρ ρ' : Tape T), (∀ l n, readTape ρ (addr (pre ++ i :: l)) n =
      readTape ρ' (addr (pre ++ i :: l)) n) →
      (f i).eval (withTape M ρ) = (f i).eval (withTape M ρ'))
    (hprob : ∀ i < N, p ≤ tapeProb T (fun ρ => (f i).eval (withTape M ρ) ≠ none)) :
    1 - (1 - p) ^ N ≤
      tapeProb T (fun ρ => (firstSome (List.range N) f).eval (withTape M ρ) ≠ none) := by
  apply rnd_ne_none_ge T (fun ρ : Tape T => (firstSome (List.range N) f).eval (withTape M ρ))
    ((1 - p) ^ N)
  have hev : tapeProb T (fun ρ : Tape T => (firstSome (List.range N) f).eval (withTape M ρ) = none) =
      tapeProb T (fun ρ : Tape T => ∀ i < N, (f i).eval (withTape M ρ) = none) := by
    congr 1
    funext ρ
    apply propext
    rw [afa_firstSome_eval_none_iff]
    simp only [List.mem_range]
  show tapeProb T (fun ρ : Tape T => (firstSome (List.range N) f).eval (withTape M ρ) = none) ≤
    (1 - p) ^ N
  rw [hev]
  exact afa_allNone_prob M pre f T N p hp1 hloc hprob

-- proof of `afa_cond_prob` by claude-haiku (fallback, compile round 2)
/-- Conditioning on a first stage: if `φ` reads only the cells
`addr (pre ++ i :: _)`, every event `Ev b` reads only the other cells, and
`Ev b` has probability at least `c` for every good outcome `b`, then
`c · P(φ good) ≤ P(φ good ∧ Ev φ)`.
Proof: split both sides over the finitely many values `b ∈ univ.image φ`
with `Good b` (`Finset.card_eq_sum_card_fiberwise`, classical): the event
`φ ρ = b ∧ Ev b ρ` has probability `P(φ = b) · P(Ev b) ≥ c · P(φ = b)` by
`afa_indep_prefix` (with `E₁ = Ev b`, `E₂ = (φ · = b)`); sum
(`Finset.sum_le_sum`, `Finset.mul_sum`). -/
theorem afa_cond_prob {T : ℕ} {β : Type} [DecidableEq β] (pre : List ℕ) (i : ℕ)
    (φ : Tape T → β) (Good : β → Prop) (Ev : β → Tape T → Prop) (c : ℝ) (hc : 0 ≤ c)
    (hφ : ∀ ρ ρ' : Tape T, (∀ l n, readTape ρ (addr (pre ++ i :: l)) n =
      readTape ρ' (addr (pre ++ i :: l)) n) → φ ρ = φ ρ')
    (hEv : ∀ b (ρ ρ' : Tape T), (∀ p n, (∀ l, p ≠ addr (pre ++ i :: l)) →
      readTape ρ p n = readTape ρ' p n) → (Ev b ρ ↔ Ev b ρ'))
    (hgood : ∀ b, Good b → c ≤ tapeProb T (Ev b)) :
    c * tapeProb T (fun ρ => Good (φ ρ)) ≤ tapeProb T (fun ρ => Good (φ ρ) ∧ Ev (φ ρ) ρ) := by
  classical
  obtain ⟨B, hBdef⟩ : ∃ B : Finset β, B = (univ : Finset (Tape T)).image φ := ⟨_, rfl⟩
  have hmemB : ∀ ρ : Tape T, φ ρ ∈ B := fun ρ => by
    rw [hBdef]
    exact Finset.mem_image_of_mem φ (Finset.mem_univ ρ)
  have fib : ∀ P : Tape T → Prop,
      tapeProb T P = ∑ b ∈ B, tapeProb T (fun ρ => P ρ ∧ φ ρ = b) := by
    intro P
    have hcard : (univ.filter P).card =
        ∑ b ∈ B, (univ.filter (fun ρ => P ρ ∧ φ ρ = b)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := B)
        (by intro ρ _; exact hmemB ρ)]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.filter_filter]
    unfold tapeProb
    rw [← Finset.sum_div]
    congr 1
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr
  have hL : tapeProb T (fun ρ => Good (φ ρ)) =
      ∑ b ∈ B, tapeProb T (fun ρ => Good (φ ρ) ∧ φ ρ = b) := fib _
  have hR : tapeProb T (fun ρ => Good (φ ρ) ∧ Ev (φ ρ) ρ) =
      ∑ b ∈ B, tapeProb T (fun ρ => (Good (φ ρ) ∧ Ev (φ ρ) ρ) ∧ φ ρ = b) := fib _
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : Good b
  · have e1 : (fun ρ : Tape T => Good (φ ρ) ∧ φ ρ = b) = (fun ρ : Tape T => φ ρ = b) := by
      funext ρ
      apply propext
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hb, h⟩
    have e2 : (fun ρ : Tape T => (Good (φ ρ) ∧ Ev (φ ρ) ρ) ∧ φ ρ = b) =
        (fun ρ : Tape T => Ev b ρ ∧ φ ρ = b) := by
      funext ρ
      apply propext
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩
        exact ⟨h2 ▸ h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2 ▸ hb, h2 ▸ h1⟩, h2⟩
    rw [e1, e2]
    have hi := afa_indep_prefix pre i (Ev b) (fun ρ : Tape T => φ ρ = b) (hEv b)
      (fun ρ ρ' h => by rw [hφ ρ ρ' h])
    have hgb := hgood b hb
    have hnn := rnd_tapeProb_nonneg T (fun ρ : Tape T => φ ρ = b)
    rw [hi]
    exact mul_le_mul_of_nonneg_right hgb hnn
  · have e1 : (fun ρ : Tape T => Good (φ ρ) ∧ φ ρ = b) = (fun _ : Tape T => False) := by
      funext ρ
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        exact absurd (h2 ▸ h1) hb
      · intro h
        exact False.elim h
    have hz : tapeProb T (fun _ : Tape T => False) = 0 := by
      unfold tapeProb
      simp
    rw [e1, hz, mul_zero]
    exact rnd_tapeProb_nonneg _ _

/-- The `u`-cell event at the injective addresses `a` (all inside the tape,
range `n < T`) splits off its last cell.
Proof: `Fin.forall_fin_succ'`-style: `∀ i : Fin (u+1)` is `∀ i : Fin u` at
`Fin.castSucc i` and the case `Fin.last u` (`Fin.lastCases`). -/
theorem afa_fiber_snoc {T u n : ℕ} (a : Fin (u + 1) → ℕ) (w : Fin (u + 1) → Fin (n + 1))
    (ρ : Tape T) :
    (∀ i, readTape ρ (a i) n = w i) ↔
      (∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i)) ∧
        readTape ρ (a (Fin.last u)) n = w (Fin.last u) := by
  constructor
  · intro h
    exact ⟨fun i => h _, h _⟩
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | last => exact h2
    | cast i => exact h1 i

-- proof of `afa_card_fiber` by claude-haiku (fallback, compile round 1)
/-- Uniform cells: for injective addresses `a i < T` and a range `n < T`, every
value pattern `w` of the `u` cells is taken on exactly a `(n+1)^{-u}`
fraction of the tapes.
Proof: induction on `u`. `u = 0`: the filter is `univ`. Step: by
`afa_fiber_snoc` the event is `E₁ ∧ E₂` with `E₁` the pattern of the first `u`
cells (reads only the addresses in `s = univ.image (a ∘ Fin.castSucc)`) and
`E₂` the last cell (reads only `a (Fin.last u) ∉ s`, by injectivity).
`rtr_card_indep s` gives `card (E₁ ∧ E₂) · card = card E₁ · card E₂`;
`rtr_card_cell` (with `v = (w (Fin.last u)).val`, `Fin.ext_iff`) gives
`card E₂ · (n + 1) = card`; the induction hypothesis for `a ∘ Fin.castSucc`
gives `card E₁ · (n+1)^u = card`; `pow_succ` and cancel `card > 0`
(`rtr_card_tape_pos`, `Nat.eq_of_mul_eq_mul_right`). -/
theorem afa_card_fiber {T u n : ℕ} (a : Fin u → ℕ) (ha : Function.Injective a)
    (haT : ∀ i, a i < T) (hn : n < T) (w : Fin u → Fin (n + 1)) :
    (univ.filter (fun ρ : Tape T => ∀ i, readTape ρ (a i) n = w i)).card * (n + 1) ^ u =
      Fintype.card (Tape T) := by
  suffices H : ∀ (u : ℕ) (a : Fin u → ℕ), Function.Injective a → (∀ i, a i < T) →
      ∀ w : Fin u → Fin (n + 1),
        (univ.filter (fun ρ : Tape T => ∀ i, readTape ρ (a i) n = w i)).card * (n + 1) ^ u =
          Fintype.card (Tape T) by
    exact H u a ha haT w
  intro u
  induction u with
  | zero =>
    intro a _ _ w
    simp
  | succ u ih =>
    intro a ha haT w
    have hsplit : (univ.filter (fun ρ : Tape T => ∀ i, readTape ρ (a i) n = w i)) =
        univ.filter (fun ρ : Tape T =>
          (∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i)) ∧
            readTape ρ (a (Fin.last u)) n = w (Fin.last u)) :=
      Finset.filter_congr (fun ρ _ => afa_fiber_snoc a w ρ)
    have hmem : ∀ i : Fin u, a (Fin.castSucc i) ∈
        Finset.univ.image (fun i : Fin u => a (Fin.castSucc i)) :=
      fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hlast : a (Fin.last u) ∉ Finset.univ.image (fun i : Fin u => a (Fin.castSucc i)) := by
      intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact (Fin.castSucc_lt_last j).ne (ha hj)
    have h₁ : ∀ ρ ρ' : Tape T,
        (∀ p ∈ Finset.univ.image (fun i : Fin u => a (Fin.castSucc i)), ∀ m,
          readTape ρ p m = readTape ρ' p m) →
        ((∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i)) ↔
          (∀ i : Fin u, readTape ρ' (a (Fin.castSucc i)) n = w (Fin.castSucc i))) := by
      intro ρ ρ' hag
      exact forall_congr' fun i => by rw [hag _ (hmem i) n]
    have h₂ : ∀ ρ ρ' : Tape T,
        (∀ p, p ∉ Finset.univ.image (fun i : Fin u => a (Fin.castSucc i)) → ∀ m,
          readTape ρ p m = readTape ρ' p m) →
        (readTape ρ (a (Fin.last u)) n = w (Fin.last u) ↔
          readTape ρ' (a (Fin.last u)) n = w (Fin.last u)) := by
      intro ρ ρ' hag
      rw [hag _ hlast n]
    have hkey := rtr_card_indep (Finset.univ.image (fun i : Fin u => a (Fin.castSucc i)))
      (fun ρ : Tape T => ∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i))
      (fun ρ : Tape T => readTape ρ (a (Fin.last u)) n = w (Fin.last u)) h₁ h₂
    have hkey' : (univ.filter (fun ρ : Tape T =>
          (∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i)) ∧
            readTape ρ (a (Fin.last u)) n = w (Fin.last u))).card * Fintype.card (Tape T) =
        (univ.filter (fun ρ : Tape T =>
          ∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i))).card *
        (univ.filter (fun ρ : Tape T => readTape ρ (a (Fin.last u)) n = w (Fin.last u))).card := by
      convert hkey
    have hcell : (univ.filter (fun ρ : Tape T =>
          readTape ρ (a (Fin.last u)) n = w (Fin.last u))).card * (n + 1) =
        Fintype.card (Tape T) := by
      have hc := rtr_card_cell (a (Fin.last u)) n (w (Fin.last u)).val (haT (Fin.last u)) hn
        (Nat.lt_succ_iff.mp (w (Fin.last u)).isLt)
      have hcf : (univ.filter (fun ρ : Tape T =>
            readTape ρ (a (Fin.last u)) n = w (Fin.last u))) =
          univ.filter (fun ρ : Tape T =>
            (readTape ρ (a (Fin.last u)) n).val = (w (Fin.last u)).val) :=
        Finset.filter_congr (fun ρ _ => Fin.ext_iff)
      rw [hcf]
      exact hc
    have ihE : (univ.filter (fun ρ : Tape T =>
          ∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i))).card *
        (n + 1) ^ u = Fintype.card (Tape T) :=
      ih (fun i => a (Fin.castSucc i)) (ha.comp (Fin.castSucc_injective u))
        (fun i => haT (Fin.castSucc i)) (fun i => w (Fin.castSucc i))
    have hN : 0 < Fintype.card (Tape T) := rtr_card_tape_pos T
    rw [hsplit]
    apply Nat.eq_of_mul_eq_mul_right hN
    calc (univ.filter (fun ρ : Tape T =>
            (∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i)) ∧
              readTape ρ (a (Fin.last u)) n = w (Fin.last u))).card * (n + 1) ^ (u + 1) *
          Fintype.card (Tape T)
        = ((univ.filter (fun ρ : Tape T =>
            (∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i)) ∧
              readTape ρ (a (Fin.last u)) n = w (Fin.last u))).card *
            Fintype.card (Tape T)) * (n + 1) ^ (u + 1) := by ring
      _ = ((univ.filter (fun ρ : Tape T =>
            ∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i))).card *
          (univ.filter (fun ρ : Tape T => readTape ρ (a (Fin.last u)) n = w (Fin.last u))).card) *
          (n + 1) ^ (u + 1) := by rw [hkey']
      _ = ((univ.filter (fun ρ : Tape T =>
            ∀ i : Fin u, readTape ρ (a (Fin.castSucc i)) n = w (Fin.castSucc i))).card *
          (n + 1) ^ u) * ((univ.filter (fun ρ : Tape T =>
            readTape ρ (a (Fin.last u)) n = w (Fin.last u))).card * (n + 1)) := by ring
      _ = Fintype.card (Tape T) * Fintype.card (Tape T) := by rw [ihE, hcell]

-- proof of `afa_tapeProb_cells` by claude-haiku (fallback, compile round 2)
open Classical in
/-- The `u` cells at injective addresses are uniform on `Fin u → Fin (n+1)`: a
set `Good` of patterns has probability `|Good| / (n+1)^u`.
Proof: the filter is the disjoint union over `w ∈ Good` of the fibers of
`afa_card_fiber` (`Finset.card_eq_sum_card_fiberwise` with
`ρ ↦ (fun i => readTape ρ (a i) n)`, or `Finset.card_biUnion`); each fiber has
`card / (n+1)^u` tapes; unfold `tapeProb`, `field_simp`. -/
theorem afa_tapeProb_cells {T u n : ℕ} (a : Fin u → ℕ) (ha : Function.Injective a)
    (haT : ∀ i, a i < T) (hn : n < T) (Good : Finset (Fin u → Fin (n + 1))) :
    tapeProb T (fun ρ => (fun i => readTape ρ (a i) n) ∈ Good) =
      (Good.card : ℝ) / ((n : ℝ) + 1) ^ u := by
  have hN : (0 : ℝ) < (Fintype.card (Tape T) : ℝ) := by
    exact_mod_cast rtr_card_tape_pos T
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ u := by positivity
  have hfib : (univ.filter (fun ρ : Tape T => (fun i => readTape ρ (a i) n) ∈ Good)).card =
      ∑ w ∈ Good, (univ.filter (fun ρ : Tape T => ∀ i, readTape ρ (a i) n = w i)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ρ : Tape T => (fun i => readTape ρ (a i) n))
      (t := Good) (by intro ρ hρ; exact (Finset.mem_filter.mp hρ).2)]
    apply Finset.sum_congr rfl
    intro w hw
    congr 1
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact fun i => congrFun h.2 i
    · intro h
      have hf : (fun i => readTape ρ (a i) n) = w := funext h
      exact ⟨by rw [hf]; exact hw, hf⟩
  have hcell : ∀ w ∈ Good,
      (univ.filter (fun ρ : Tape T => ∀ i, readTape ρ (a i) n = w i)).card * (n + 1) ^ u =
        Fintype.card (Tape T) :=
    fun w _ => afa_card_fiber a ha haT hn w
  have hsum2 : (univ.filter (fun ρ : Tape T => (fun i => readTape ρ (a i) n) ∈ Good)).card *
      (n + 1) ^ u = Good.card * Fintype.card (Tape T) := by
    rw [hfib, Finset.sum_mul, Finset.sum_congr rfl hcell, Finset.sum_const, smul_eq_mul]
  have h3 : ((univ.filter (fun ρ : Tape T => (fun i => readTape ρ (a i) n) ∈ Good)).card : ℝ) *
      ((n : ℝ) + 1) ^ u = (Good.card : ℝ) * (Fintype.card (Tape T) : ℝ) := by
    exact_mod_cast hsum2
  unfold tapeProb
  rw [div_eq_div_iff (ne_of_gt hN) (ne_of_gt hpos)]
  convert h3

end Tapes



/-! ## Graphs: excess, forests and feedback vertex sets -/

section Graphs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The sub-multigraph of `G` with edge set `F`; it is definitionally the graph
`⟨fun e => G.ends e.1⟩` of the `MGraph.famSub_*` lemmas. -/
def afaSub (G : MGraph V E) (F : Finset E) : MGraph V {e // e ∈ F} := ⟨fun e => G.ends e.1⟩

-- proof of `afa_numComp_eq_card_comps` by claude-haiku (fallback, compile round 1)
/-- The number of components is the number of distinct component vertex sets.
Proof: unfold `numComp`; for `v, w ∈ X`, `compVerts X v = compVerts X w` iff
`connectedComponentMk v = connectedComponentMk w` (both iff
`(G.adjGraph X).Reachable v w`: `ConnectedComponent.eq`,
`MGraph.famCompVerts_eq_of_mem`, `MGraph.famCompVerts_self`,
`inPi_zero_mono_mem_compVerts`). So
`X.image (compVerts X) = (X.image mk).image g` for a map `g` injective on
`X.image mk` (or use `Finset.card_bij` between the two images). -/
theorem afa_numComp_eq_card_comps (G : MGraph V E) (X : Finset V) :
    G.numComp X = (X.image (G.compVerts X)).card := by
  classical
  have key : ∀ v : V, G.compVerts X v = X.filter (fun w =>
      (G.adjGraph X).connectedComponentMk w = (G.adjGraph X).connectedComponentMk v) := by
    intro v
    ext w
    simp only [MGraph.compVerts, Finset.mem_filter, SimpleGraph.ConnectedComponent.eq]
    exact and_congr Iff.rfl ⟨fun h => h.symm, fun h => h.symm⟩
  have h1 : X.image (G.compVerts X) = X.image (fun v => X.filter (fun w =>
      (G.adjGraph X).connectedComponentMk w = (G.adjGraph X).connectedComponentMk v)) := by
    congr 1
    funext v
    exact key v
  have h2 : X.image (fun v => X.filter (fun w =>
      (G.adjGraph X).connectedComponentMk w = (G.adjGraph X).connectedComponentMk v)) =
      (X.image (G.adjGraph X).connectedComponentMk).image
        (fun c => X.filter (fun w => (G.adjGraph X).connectedComponentMk w = c)) := by
    rw [Finset.image_image]
    rfl
  have hinj : Set.InjOn (fun c => X.filter (fun w => (G.adjGraph X).connectedComponentMk w = c))
      ↑(X.image (G.adjGraph X).connectedComponentMk) := by
    intro c1 hc1 c2 hc2 heq
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp hc2
    have heq' : X.filter (fun w => (G.adjGraph X).connectedComponentMk w =
        (G.adjGraph X).connectedComponentMk v1) =
        X.filter (fun w => (G.adjGraph X).connectedComponentMk w =
          (G.adjGraph X).connectedComponentMk v2) := heq
    have hmem : v1 ∈ X.filter (fun w => (G.adjGraph X).connectedComponentMk w =
        (G.adjGraph X).connectedComponentMk v2) := by
      rw [← heq']
      exact Finset.mem_filter.mpr ⟨hv1, rfl⟩
    exact (Finset.mem_filter.mp hmem).2
  unfold MGraph.numComp
  rw [h1, h2]
  exact (Finset.card_image_of_injOn hinj).symm

-- proof of `afa_excess_eq_sum` by claude-haiku (fallback, compile round 1)
/-- The excess is the sum of the excesses `|E(C)| - |C| + 1` of the components.
Proof: unfold `excess`; `MGraph.famSum_edges_comps`, `MGraph.famSum_card_comps`,
`afa_numComp_eq_card_comps`; push the casts (`Nat.cast_sum`) and
`Finset.sum_add_distrib`, `Finset.sum_sub_distrib`, `Finset.card_eq_sum_ones`. -/
theorem afa_excess_eq_sum (G : MGraph V E) (X : Finset V) :
    G.excess X = ∑ C ∈ X.image (G.compVerts X), (((G.edgesIn C).card : ℤ) - C.card + 1) := by
  unfold MGraph.excess
  rw [G.famSum_edges_comps X, G.famSum_card_comps X, afa_numComp_eq_card_comps G X]
  push_cast
  first
    | simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    | (rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp)

-- proof of `afa_excess_le_zero_of_forest` by claude-haiku (fallback, compile round 1)
/-- A forest has excess at most `0`.
Proof: `afa_excess_eq_sum`; every term is `≤ 0` by `MGraph.famInPi_comp_bound`
with `r = 0` (a component is `compVerts X v` for `v ∈ X`, `Finset.mem_image`);
`Finset.sum_nonpos`. -/
theorem afa_excess_le_zero_of_forest (G : MGraph V E) {X : Finset V} (h : G.InPi 0 X) :
    G.excess X ≤ 0 := by
  rw [afa_excess_eq_sum G X]
  apply Finset.sum_nonpos
  intro C hC
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
  have hb := G.famInPi_comp_bound h hv
  omega

-- proof of `afa_forest_of_excess_le_zero` by claude-haiku (fallback, compile round 1)
/-- A set of excess at most `0` induces a forest.
Proof: by `afa_excess_eq_sum` the excess is a sum of terms which are all
`≥ 0`: a component `C = compVerts X w` is non-empty and connected
(`MGraph.famCompVerts_self`, `MGraph.famComp_conn`), so its term is
`G.excess C ≥ 0` (`MGraph.famExcess_conn`, `MGraph.excess_nonneg`). A sum of
non-negative terms that is `≤ 0` has all terms `0`
(`Finset.sum_eq_zero_iff_of_nonneg`). For `v ∈ X` the term of
`compVerts X v` is `0`; rewrite `compEdges` with `MGraph.famCompEdges_eq`;
`omega`. -/
theorem afa_forest_of_excess_le_zero (G : MGraph V E) {X : Finset V} (h : G.excess X ≤ 0) :
    G.InPi 0 X := by
  have hnn : ∀ C ∈ X.image (G.compVerts X),
      (0 : ℤ) ≤ ((G.edgesIn C).card : ℤ) - C.card + 1 := by
    intro C hC
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
    have hne : (G.compVerts X w).Nonempty := ⟨w, G.famCompVerts_self hw⟩
    have hconn : ∀ a ∈ G.compVerts X w, ∀ b ∈ G.compVerts X w,
        (G.adjGraph (G.compVerts X w)).Reachable a b :=
      fun a ha b hb => G.famComp_conn ha hb
    have h1 := G.excess_nonneg (G.compVerts X w)
    rw [G.famExcess_conn hne hconn] at h1
    exact h1
  have hzero : ∑ C ∈ X.image (G.compVerts X), (((G.edgesIn C).card : ℤ) - C.card + 1) = 0 :=
    le_antisymm (by rw [← afa_excess_eq_sum G X]; exact h) (Finset.sum_nonneg hnn)
  unfold MGraph.InPi
  intro v hv
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero (G.compVerts X v)
    (Finset.mem_image_of_mem _ hv)
  rw [G.famCompEdges_eq X v]
  omega

/-- The excess is at most the number of edges.
Proof: unfold `excess`, `numComp`; `numComp X ≤ |X|` (`Finset.card_image_le`);
`omega`/`linarith` after `push_cast`. -/
theorem afa_excess_le_edges (G : MGraph V E) (X : Finset V) :
    G.excess X ≤ (G.edgesIn X).card := by
  classical
  have h : G.numComp X ≤ X.card := by unfold MGraph.numComp; exact Finset.card_image_le
  unfold MGraph.excess
  have : ((G.numComp X : ℕ) : ℤ) ≤ (X.card : ℤ) := by exact_mod_cast h
  linarith

/-- Reachability in an edge subgraph is monotone in the edge set.
Proof: `MGraph.famEmb_reach` with `G := afaSub G F₂`, `H := afaSub G F₁`,
`f e := ⟨e.1, h e.2⟩`, `hends := fun _ => rfl`, `Y = X`. -/
theorem afa_sub_reach_mono (G : MGraph V E) {F₁ F₂ : Finset E} (h : F₁ ⊆ F₂) (X : Finset V)
    {a b : V} (hr : ((afaSub G F₁).adjGraph X).Reachable a b) :
    ((afaSub G F₂).adjGraph X).Reachable a b :=
  (afaSub G F₂).famEmb_reach (afaSub G F₁) (fun e => ⟨e.1, h e.2⟩) (fun _ => rfl)
    (subset_refl X) hr

-- proof of `afa_sub_empty_inPi` by claude-haiku (fallback, compile round 3)
/-- An edgeless graph is a forest.
Proof: for `v ∈ X`, `compEdges` is empty (the edge type `{e // e ∈ ∅}` is
empty: `Finset.eq_empty_of_isEmpty` or `Finset.card_eq_zero` with
`Finset.univ_eq_empty`), and `1 ≤ |compVerts X v|` since `v` belongs to it
(`MGraph.famCompVerts_self`, `Finset.card_pos`). -/
theorem afa_sub_empty_inPi (G : MGraph V E) (X : Finset V) : (afaSub G ∅).InPi 0 X := by
  unfold MGraph.InPi
  intro v hv
  have h0 : (afaSub G ∅).compEdges X v = ∅ := by
    exact Finset.eq_empty_of_forall_notMem (fun e _ => absurd e.2 (Finset.notMem_empty _))
  have hpos : 0 < ((afaSub G ∅).compVerts X v).card :=
    Finset.card_pos.mpr ⟨v, (afaSub G ∅).famCompVerts_self hv⟩
  rw [h0, Finset.card_empty]
  omega

-- proof of `afa_sub_numComp_insert_of_reach` by claude-haiku (fallback, compile round 2)
/-- Adding an edge `a` whose ends `u, v` are equal or already connected (or
which does not lie in `X`) does not change the components.
Proof: the adjacency of `afaSub G (insert a F)` on `X` is that of
`afaSub G F` plus possibly `u ~ v`; if `u = v` there is no new adjacency
(`adjGraph` needs `u ≠ v`); if `u, v` are reachable the new adjacency is
inside a reachability class; if `a ∉ G.edgesIn X` it is not an adjacency of
`X`. So both graphs have the same `Reachable` relation (`Reachable.mono` one
way, `MGraph.famReach_split` the other), hence the same `compVerts`; conclude
with `afa_numComp_eq_card_comps`. -/
theorem afa_sub_numComp_insert_of_reach (G : MGraph V E) (F : Finset E) (X : Finset V)
    {a : E} {u v : V} (hends : G.ends a = s(u, v))
    (h : a ∉ G.edgesIn X ∨ u = v ∨ ((afaSub G F).adjGraph X).Reachable u v) :
    (afaSub G (insert a F)).numComp X = (afaSub G F).numComp X := by
  have hR : ∀ x y : V, ((afaSub G (insert a F)).adjGraph X).Reachable x y ↔
      ((afaSub G F).adjGraph X).Reachable x y := by
    intro x y
    have hadj1 : ∀ p q, ((afaSub G (insert a F)).adjGraph X).Adj p q →
        ((afaSub G F).adjGraph X).Reachable p q := by
      intro p q hpq
      obtain ⟨hp, hq, hne, e, he⟩ := hpq
      by_cases he' : e.1 ∈ F
      · exact SimpleGraph.Adj.reachable (show p ∈ X ∧ q ∈ X ∧ p ≠ q ∧
          ∃ e' : {e' // e' ∈ F}, G.ends e'.1 = s(p, q) from ⟨hp, hq, hne, ⟨e.1, he'⟩, he⟩)
      · have hea : e.1 = a := by
          have hmem := e.2
          rw [Finset.mem_insert] at hmem
          exact hmem.resolve_right he'
        have he2 : G.ends a = s(p, q) := by
          rw [← hea]
          exact he
        rcases h with h1 | h2 | h3
        · exfalso
          have hall : ∀ w ∈ G.ends a, w ∈ X := by
            intro w hw
            rw [he2, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact hp
            · exact hq
          exact h1 (show a ∈ G.edgesIn X from Finset.mem_filter.mpr ⟨Finset.mem_univ a, hall⟩)
        · exfalso
          rw [hends, Sym2.eq_iff] at he2
          rcases he2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hne (h3.symm.trans (h2.trans h4))
          · exact hne (h4.symm.trans (h2.symm.trans h3))
        · have hs : s(p, q) = s(u, v) := he2.symm.trans hends
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · rw [h4, h5]
            exact h3
          · rw [h4, h5]
            exact h3.symm
    have hle : (afaSub G F).adjGraph X ≤ (afaSub G (insert a F)).adjGraph X := by
      intro p q hpq
      obtain ⟨hp, hq, hne, e, he⟩ := hpq
      exact show p ∈ X ∧ q ∈ X ∧ p ≠ q ∧
          ∃ e' : {e' // e' ∈ insert a F}, G.ends e'.1 = s(p, q) from
        ⟨hp, hq, hne, ⟨e.1, Finset.mem_insert_of_mem e.2⟩, he⟩
    constructor
    · intro hxy
      obtain ⟨w⟩ := hxy
      have key : ∀ (p q : V) (w' : ((afaSub G (insert a F)).adjGraph X).Walk p q),
          ((afaSub G F).adjGraph X).Reachable p q := by
        intro p q w'
        induction w' with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih => exact (hadj1 _ _ hadj).trans ih
      exact key x y w
    · intro hxy
      exact hxy.mono hle
  have hcv : ∀ v : V, (afaSub G (insert a F)).compVerts X v = (afaSub G F).compVerts X v := by
    intro v
    unfold MGraph.compVerts
    ext w
    simp only [Finset.mem_filter, hR]
  have hfun : (afaSub G (insert a F)).compVerts X = (afaSub G F).compVerts X := funext hcv
  rw [afa_numComp_eq_card_comps (afaSub G (insert a F)) X,
    afa_numComp_eq_card_comps (afaSub G F) X, hfun]

-- proof of `afa_sub_numComp_insert_bridge` by claude-haiku (fallback, compile round 1)
/-- Adding an edge `a` of `G[X]` between two vertices `u ≠ v` in different
components merges two components.
Proof: with `A = (afaSub G F).adjGraph X ≤ B = (afaSub G (insert a F)).adjGraph X`,
`φ = ConnectedComponent.map (SimpleGraph.Hom.ofLE hAB)`; `X.image B.mk =
(X.image A.mk).image φ` (`ConnectedComponent.map_mk`). `φ` is not injective
on `X.image A.mk`: `A.mk u ≠ A.mk v` (`ConnectedComponent.eq`, `h`) but
`φ (A.mk u) = φ (A.mk v)` since `B.Adj u v`. So the image is strictly smaller
(`Finset.card_image_iff`, `Finset.card_image_le`); unfold `numComp`. -/
theorem afa_sub_numComp_insert_bridge (G : MGraph V E) (F : Finset E) (X : Finset V)
    {a : E} {u v : V} (ha : a ∈ G.edgesIn X) (hends : G.ends a = s(u, v)) (huv : u ≠ v)
    (h : ¬ ((afaSub G F).adjGraph X).Reachable u v) :
    (afaSub G (insert a F)).numComp X + 1 ≤ (afaSub G F).numComp X := by
  classical
  unfold MGraph.edgesIn at ha
  have hu : u ∈ X ∧ v ∈ X := by
    have h1 : ∀ w ∈ G.ends a, w ∈ X := (Finset.mem_filter.mp ha).2
    exact ⟨h1 u (by rw [hends]; exact Sym2.mem_mk_left u v),
      h1 v (by rw [hends]; exact Sym2.mem_mk_right u v)⟩
  have hle : (afaSub G F).adjGraph X ≤ (afaSub G (insert a F)).adjGraph X := by
    intro p q hpq
    obtain ⟨hp, hq, hne, e, he⟩ := hpq
    exact show p ∈ X ∧ q ∈ X ∧ p ≠ q ∧
        ∃ e' : {e' // e' ∈ insert a F}, G.ends e'.1 = s(p, q) from
      ⟨hp, hq, hne, ⟨e.1, Finset.mem_insert_of_mem e.2⟩, he⟩
  have himg : X.image ((afaSub G (insert a F)).adjGraph X).connectedComponentMk =
      (X.image ((afaSub G F).adjGraph X).connectedComponentMk).image
        (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)) := by
    rw [Finset.image_image]
    rfl
  have hnoinj : ¬ Set.InjOn (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle))
      ↑(X.image ((afaSub G F).adjGraph X).connectedComponentMk) := by
    intro hinj
    have hφeq : (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle))
        (((afaSub G F).adjGraph X).connectedComponentMk u) =
        (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle))
        (((afaSub G F).adjGraph X).connectedComponentMk v) := by
      show ((afaSub G (insert a F)).adjGraph X).connectedComponentMk u =
        ((afaSub G (insert a F)).adjGraph X).connectedComponentMk v
      rw [SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable (show u ∈ X ∧ v ∈ X ∧ u ≠ v ∧
          ∃ e : {e // e ∈ insert a F}, G.ends e.1 = s(u, v) from
        ⟨hu.1, hu.2, huv, ⟨a, Finset.mem_insert_self a F⟩, hends⟩)
    have hm := hinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu.1))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu.2)) hφeq
    exact h (SimpleGraph.ConnectedComponent.eq.mp hm)
  have hne : ((X.image ((afaSub G F).adjGraph X).connectedComponentMk).image
      (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle))).card ≠
      (X.image ((afaSub G F).adjGraph X).connectedComponentMk).card :=
    fun heq => hnoinj (Finset.card_image_iff.mp heq)
  have hle2 : ((X.image ((afaSub G F).adjGraph X).connectedComponentMk).image
      (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle))).card ≤
      (X.image ((afaSub G F).adjGraph X).connectedComponentMk).card :=
    Finset.card_image_le
  unfold MGraph.numComp
  rw [himg]
  omega

-- proof of `afa_sub_excess_insert_cycle` by claude-haiku (fallback, compile round 1)
/-- Adding an edge of `G[X]` that closes a cycle raises the excess by one.
Proof: unfold `excess`; the edge count goes up by one
(`MGraph.famSub_edgesIn_card`, `MGraph.famFilter_insert_card`), the component
count is unchanged (`afa_sub_numComp_insert_of_reach`); `push_cast; ring`. -/
theorem afa_sub_excess_insert_cycle (G : MGraph V E) (F : Finset E) (X : Finset V)
    {a : E} (haF : a ∉ F) (ha : a ∈ G.edgesIn X) {u v : V} (hends : G.ends a = s(u, v))
    (h : u = v ∨ ((afaSub G F).adjGraph X).Reachable u v) :
    (afaSub G (insert a F)).excess X = (afaSub G F).excess X + 1 := by
  unfold MGraph.excess
  rw [afa_sub_numComp_insert_of_reach G F X hends (Or.inr h)]
  unfold afaSub
  rw [G.famSub_edgesIn_card (insert a F) X, G.famSub_edgesIn_card F X,
    G.famFilter_insert_card F X haF]
  simp only [ha, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring

-- proof of `afa_sub_excess_insert_bridge` by claude-haiku (fallback, compile round 1)
/-- Adding an edge that does not close a cycle does not raise the excess.
Proof: if `a ∉ G.edgesIn X` the edges and components of `X` are unchanged
(`MGraph.famFilter_insert_card`, `MGraph.famSub_numComp_insert_out`). Else
write `G.ends a = s(u, v)` (`Sym2.ind`/`Quot.out`); by `h`, `u ≠ v` and they
are not reachable; one more edge (`MGraph.famFilter_insert_card`) and one
component fewer (`afa_sub_numComp_insert_bridge`); unfold `excess`, `omega`. -/
theorem afa_sub_excess_insert_bridge (G : MGraph V E) (F : Finset E) (X : Finset V)
    {a : E} (haF : a ∉ F)
    (h : ¬ (a ∈ G.edgesIn X ∧ ∃ u v, G.ends a = s(u, v) ∧
      (u = v ∨ ((afaSub G F).adjGraph X).Reachable u v))) :
    (afaSub G (insert a F)).excess X ≤ (afaSub G F).excess X := by
  by_cases ha : a ∈ G.edgesIn X
  · obtain ⟨u, v, hs⟩ : ∃ u v, G.ends a = s(u, v) :=
      Sym2.ind (f := fun i => ∃ u v, i = s(u, v)) (fun x y => ⟨x, y, rfl⟩) (G.ends a)
    have hnr : u ≠ v ∧ ¬ ((afaSub G F).adjGraph X).Reachable u v := by
      constructor
      · intro huv
        exact h ⟨ha, u, v, hs, Or.inl huv⟩
      · intro hr
        exact h ⟨ha, u, v, hs, Or.inr hr⟩
    have hb := afa_sub_numComp_insert_bridge G F X ha hs hnr.1 hnr.2
    have hfe := G.famFilter_insert_card F X haF
    simp only [ha, ↓reduceIte] at hfe
    unfold MGraph.excess
    unfold afaSub at hb ⊢
    rw [G.famSub_edgesIn_card (insert a F) X, G.famSub_edgesIn_card F X]
    omega
  · have hn := G.famSub_numComp_insert_out F X ha
    have hfe := G.famFilter_insert_card F X haF
    simp only [ha, ↓reduceIte, add_zero] at hfe
    unfold MGraph.excess
    unfold afaSub
    rw [G.famSub_edgesIn_card (insert a F) X, G.famSub_edgesIn_card F X]
    omega

-- proof of `afa_edge_forest` by claude-haiku (fallback, compile round 1)
/-- Every edge set `F` has a subset `K` of at most `ex(G_F[X])` edges whose
removal leaves a forest on `X`.
Proof: `Finset.induction_on F`. `∅`: `K = ∅`, `MGraph.excess_nonneg`,
`afa_sub_empty_inPi` (`Finset.empty_sdiff`). Step `insert a F`, `a ∉ F`, with
`K` for `F`: if `a ∈ G.edgesIn X` and its ends `u, v` satisfy
`u = v ∨ Reachable u v` in `afaSub G (F \ K)`, take `insert a K`:
`(insert a F) \ (insert a K) = F \ K`, and
`|K| + 1 ≤ ex(G_F) + 1 = ex(G_{insert a F})` by `afa_sub_reach_mono`
(`F \ K ⊆ F`) and `afa_sub_excess_insert_cycle`. Otherwise keep `K`:
`|K| ≤ ex(G_F) ≤ ex(G_{insert a F})` (`MGraph.famSub_excess_insert`), and
`(insert a F) \ K = insert a (F \ K)` is a forest because
`ex(G_{insert a (F \ K)}) ≤ ex(G_{F \ K}) ≤ 0` (`afa_sub_excess_insert_bridge`,
`afa_excess_le_zero_of_forest`, `afa_forest_of_excess_le_zero`). -/
theorem afa_edge_forest (G : MGraph V E) (X : Finset V) (F : Finset E) :
    ∃ K ⊆ F, (K.card : ℤ) ≤ (afaSub G F).excess X ∧ (afaSub G (F \ K)).InPi 0 X := by
  refine Finset.induction_on F ?_ ?_
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact (afaSub G ∅).excess_nonneg X
    · rw [Finset.sdiff_self]
      exact afa_sub_empty_inPi G X
  · intro a s has ih
    obtain ⟨K, hKs, hcardK, hforK⟩ := ih
    have haK : a ∉ K := fun h => has (hKs h)
    by_cases hC : a ∈ G.edgesIn X ∧ ∃ u v, G.ends a = s(u, v) ∧
        (u = v ∨ ((afaSub G (s \ K)).adjGraph X).Reachable u v)
    · obtain ⟨ha, u, v, hs, hcyc⟩ := hC
      refine ⟨insert a K, Finset.insert_subset_insert a hKs, ?_, ?_⟩
      · have hcard : (insert a K).card = K.card + 1 := by
          first
            | exact Finset.card_insert_of_notMem haK
            | exact Finset.card_insert_of_not_mem haK
            | simp [haK]
        have hcyc' : u = v ∨ ((afaSub G s).adjGraph X).Reachable u v := by
          rcases hcyc with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (afa_sub_reach_mono G (show s \ K ⊆ s from fun x hx =>
              (Finset.mem_sdiff.mp hx).1) X h1)
        have hcyc2 := afa_sub_excess_insert_cycle G s X has ha hs hcyc'
        rw [hcard]
        push_cast
        linarith
      · have hdiff : insert a s \ insert a K = s \ K := by
          ext x
          by_cases hx : x = a
          · subst hx
            simp [has]
          · simp [hx]
        rw [hdiff]
        exact hforK
    · refine ⟨K, hKs.trans (Finset.subset_insert a s), ?_, ?_⟩
      · have hmono : (afaSub G s).excess X ≤ (afaSub G (insert a s)).excess X :=
          G.famSub_excess_insert s X has
        linarith
      · have hdiff : insert a s \ K = insert a (s \ K) := by
          ext x
          by_cases hx : x = a
          · subst hx
            simp [haK]
          · simp [hx]
        rw [hdiff]
        have haK' : a ∉ s \ K := fun h => has (Finset.mem_sdiff.mp h).1
        have hle0 : (afaSub G (insert a (s \ K))).excess X ≤ 0 :=
          le_trans (afa_sub_excess_insert_bridge G (s \ K) X haK' hC)
            (afa_excess_le_zero_of_forest (afaSub G (s \ K)) hforK)
        exact afa_forest_of_excess_le_zero (afaSub G (insert a (s \ K))) hle0

-- proof of `afa_fvs_of_edges` by claude-haiku (fallback, compile round 3)
/-- From edges to vertices: if removing the edges `K ⊆ E(G[X])` leaves a
forest, removing one end of each edge of `K` leaves a forest.
Proof: `Fv = K.image (fun e => (G.ends e).out.1)` (`⊆ X` since `K ⊆ G.edgesIn X`,
`Sym2.out_fst_mem`), `|Fv| ≤ |K|` (`card_image_le`). An edge of
`G[X \ Fv]` is in `G.edgesIn X` and not in `K` (its first end would be in
`Fv`). So `MGraph.famInPi_emb` with `G := afaSub G (G.edgesIn X \ K)`,
`H := afaSub G (G.edgesIn (X \ Fv))`, `f e := ⟨e.1, _⟩`, `Y = X \ Fv ⊆ X` gives
`(afaSub G (G.edgesIn (X \ Fv))).InPi 0 (X \ Fv)`, and `MGraph.famSub_inPi`
(with `F = G.edgesIn (X \ Fv)`) gives `G.InPi 0 (X \ Fv)`. -/
theorem afa_fvs_of_edges (G : MGraph V E) (X : Finset V) (K : Finset E)
    (hK : K ⊆ G.edgesIn X) (hf : (afaSub G (G.edgesIn X \ K)).InPi 0 X) :
    ∃ F ⊆ X, F.card ≤ K.card ∧ G.InPi 0 (X \ F) := by
  obtain ⟨Fv, hFv⟩ : ∃ Fv : Finset V, Fv = K.image (fun e => (G.ends e).out.1) := ⟨_, rfl⟩
  have hK' : ∀ e ∈ K, ∀ x ∈ G.ends e, x ∈ X := by
    intro e he x hx
    have h1 := hK he
    unfold MGraph.edgesIn at h1
    exact (Finset.mem_filter.mp h1).2 x hx
  have hFvX : Fv ⊆ X := by
    intro x hx
    rw [hFv] at hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact hK' e he _ (Sym2.out_fst_mem (G.ends e))
  have hcard : Fv.card ≤ K.card := by
    rw [hFv]
    exact Finset.card_image_le
  refine ⟨Fv, hFvX, hcard, ?_⟩
  have hmemOK : ∀ e : E, e ∈ G.edgesIn (X \ Fv) → e ∈ G.edgesIn X \ K := by
    intro e he
    have he' := he
    unfold MGraph.edgesIn at he'
    have hall : ∀ x ∈ G.ends e, x ∈ X \ Fv := fun x hx => (Finset.mem_filter.mp he').2 x hx
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · unfold MGraph.edgesIn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
        fun x hx => (Finset.mem_sdiff.mp (hall x hx)).1⟩
    · intro heK
      have hw := hall (G.ends e).out.1 (Sym2.out_fst_mem (G.ends e))
      apply (Finset.mem_sdiff.mp hw).2
      rw [hFv]
      exact Finset.mem_image_of_mem _ heK
  have hinj : Function.Injective (fun e : {e // e ∈ G.edgesIn (X \ Fv)} =>
      (⟨e.1, hmemOK e.1 e.2⟩ : {e // e ∈ G.edgesIn X \ K})) :=
    fun e1 e2 h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have hH := (afaSub G (G.edgesIn X \ K)).famInPi_emb (afaSub G (G.edgesIn (X \ Fv)))
    (fun e => (⟨e.1, hmemOK e.1 e.2⟩ : {e // e ∈ G.edgesIn X \ K})) hinj (fun e => rfl)
    (show X \ Fv ⊆ X from fun x hx => (Finset.mem_sdiff.mp hx).1) hf
  exact G.famSub_inPi (G.edgesIn (X \ Fv)) (X \ Fv) (Finset.Subset.refl _) hH

-- proof of `afa_fvs_le_excess` by claude-haiku (fallback, compile round 1)
/-- Every `G[X]` has a feedback vertex set of size at most `ex(G[X])`.
Proof: `afa_edge_forest` with `F = G.edgesIn X` gives `K`; its excess bound is
`ex(G[X])` by `MGraph.famSub_excess_eq` (`subset_refl`); `afa_fvs_of_edges`. -/
theorem afa_fvs_le_excess (G : MGraph V E) (X : Finset V) :
    ∃ F ⊆ X, (F.card : ℤ) ≤ G.excess X ∧ G.InPi 0 (X \ F) := by
  obtain ⟨K, hKsub, hKcard, hf⟩ := afa_edge_forest G X (G.edgesIn X)
  have hex : (afaSub G (G.edgesIn X)).excess X = G.excess X :=
    G.famSub_excess_eq (G.edgesIn X) X (Finset.Subset.refl _)
  obtain ⟨Fv, hFvX, hFvcard, hin⟩ := afa_fvs_of_edges G X K hKsub hf
  have hc : (Fv.card : ℤ) ≤ K.card := by exact_mod_cast hFvcard
  exact ⟨Fv, hFvX, by linarith, hin⟩

end Graphs

-- proof of `afa_fvs_of_afdSol` by claude-haiku (fallback, compile round 1)
/-- An Almost Forest Deletion solution gives a feedback vertex set of size at
most `k + ℓ`: add a feedback vertex set of `G - S` of size `≤ ex(G - S) ≤ ℓ`.
Proof: `afa_fvs_le_excess G.toM (univ \ S)` gives `F ⊆ univ \ S`; take
`S ∪ F`: `|S ∪ F| ≤ |S| + |F| ≤ k + ℓ` (`card_union_le`, cast the `ℤ` bound,
`omega`), and `univ \ (S ∪ F) = (univ \ S) \ F` (`Finset.sdiff_union_distrib`
or `ext; simp; tauto`), so `Graph.IsFVS` holds. -/
theorem afa_fvs_of_afdSol (G : Graph) (k ℓ : ℕ) (S : Finset (Fin G.n))
    (h : G.IsAFDSol k ℓ S) : ∃ F, F.card ≤ k + ℓ ∧ G.IsFVS F := by
  unfold Graph.IsAFDSol at h
  obtain ⟨hS, hex⟩ := h
  obtain ⟨F, hFsub, hFcard, hin⟩ := afa_fvs_le_excess G.toM (Finset.univ \ S)
  have hF : (F.card : ℤ) ≤ ℓ := le_trans hFcard hex
  have hF' : F.card ≤ ℓ := by exact_mod_cast hF
  have hU := Finset.card_union_le S F
  refine ⟨S ∪ F, ?_, ?_⟩
  · omega
  · have heq : (Finset.univ : Finset (Fin G.n)) \ (S ∪ F) = (Finset.univ \ S) \ F := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    unfold Graph.IsFVS Graph.IsFVSOn
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [heq]
    exact hin

/-! ## Renumbering -/

section Transfer

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [DecidableEq V₁]
  [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]

-- proof of `afa_tr_adj` by claude-haiku (fallback, compile round 2)
/-- Adjacency in `G₂[f(X)]` between images is adjacency in `G₁[X]`, for an
injective `f` with a matching edge map `φ` hitting every edge inside `f(X)`.
Proof: unfold `MGraph.adjGraph`. (→) an edge `e₂` with ends `s(f u, f v)`
inside `f(X)` is `φ e₁` (`hsurj`), and `hends` with `Sym2.map` injectivity
(`Sym2.map.injective hf`) gives ends `s(u, v)`; `f u ∈ X.image f` gives
`u ∈ X` (`Finset.mem_image`, `hf`). (←) `hends`, `Sym2.map_pair_eq`. -/
theorem afa_tr_adj (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (u v : V₁) :
    (G₂.adjGraph (X.image f)).Adj (f u) (f v) ↔ (G₁.adjGraph X).Adj u v := by
  constructor
  · rintro ⟨hfu, hfv, hne_f, e₂, he₂⟩
    obtain ⟨e₁, he₁⟩ := hsurj e₂ (by
      rw [he₂]
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hfu
      · exact hfv)
    have h1 : (G₁.ends e₁).map f = s(f u, f v) := by
      rw [← hends e₁, he₁, he₂]
    obtain ⟨a, b, hab⟩ : ∃ a b, G₁.ends e₁ = s(a, b) :=
      Sym2.ind (f := fun i => ∃ a b, i = s(a, b)) (fun x y => ⟨x, y, rfl⟩) (G₁.ends e₁)
    rw [hab, Sym2.map_mk, Sym2.eq_iff] at h1
    have huX : u ∈ X := by
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hfu
      rwa [hf hxu] at hx
    have hvX : v ∈ X := by
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hfv
      rwa [hf hxv] at hx
    show u ∈ X ∧ v ∈ X ∧ u ≠ v ∧ ∃ e : E₁, G₁.ends e = s(u, v)
    refine ⟨huX, hvX, fun h => hne_f (congrArg f h), e₁, ?_⟩
    rw [hab]
    rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [hf h2, hf h3]
    · rw [hf h2, hf h3, Sym2.eq_swap]
  · rintro ⟨huX, hvX, huv, e₁, he₁⟩
    show f u ∈ X.image f ∧ f v ∈ X.image f ∧ f u ≠ f v ∧ ∃ e₂ : E₂, G₂.ends e₂ = s(f u, f v)
    refine ⟨Finset.mem_image_of_mem f huX, Finset.mem_image_of_mem f hvX,
      fun h => huv (hf h), φ e₁, ?_⟩
    rw [hends e₁, he₁, Sym2.map_mk]

-- proof of `afa_tr_reach` by claude-haiku (fallback, compile round 1)
/-- Reachability in `G₂[f(X)]` between images is reachability in `G₁[X]`.
Proof: (←) `f` is a homomorphism by `afa_tr_adj`, `SimpleGraph.Reachable.map`.
(→) `g = Function.invFun f` is a homomorphism back on `G₂.adjGraph (f X)`
(both ends of an adjacency lie in `f(X)`, so are `f a'`, `f b'`; then
`afa_tr_adj` and `Function.leftInverse_invFun hf`); map the walk and rewrite
`g (f u) = u`. -/
theorem afa_tr_reach (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (u v : V₁) :
    (G₂.adjGraph (X.image f)).Reachable (f u) (f v) ↔ (G₁.adjGraph X).Reachable u v := by
  constructor
  · intro hr
    haveI : Nonempty V₁ := ⟨u⟩
    obtain ⟨g, hg⟩ : ∃ g : V₂ → V₁, g = Function.invFun f := ⟨_, rfl⟩
    have hgf : ∀ x, g (f x) = x := by
      intro x
      rw [hg]
      exact Function.leftInverse_invFun hf x
    have hfg : ∀ a, a ∈ X.image f → f (g a) = a := by
      intro a ha
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp ha
      rw [hg]
      exact Function.invFun_eq ⟨x, hx⟩
    let homB : (G₂.adjGraph (X.image f)) →g (G₁.adjGraph X) :=
      { toFun := g
        map_rel' := fun {a b} h => by
          have h' := h
          obtain ⟨ha, hb, -, -⟩ := h'
          exact (afa_tr_adj G₁ G₂ f φ hf hends X hsurj (g a) (g b)).1
            (by rw [hfg a ha, hfg b hb]; exact h) }
    have key := hr.map homB
    have hu' : homB (f u) = u := hgf u
    have hv' : homB (f v) = v := hgf v
    rw [hu', hv'] at key
    exact key
  · intro hr
    let homF : (G₁.adjGraph X) →g (G₂.adjGraph (X.image f)) :=
      { toFun := f
        map_rel' := fun {a b} h => (afa_tr_adj G₁ G₂ f φ hf hends X hsurj a b).2 h }
    exact hr.map homF

-- proof of `afa_tr_compVerts` by claude-haiku (fallback, compile round 1)
/-- Components correspond.
Proof: `ext w`; unfold `MGraph.compVerts`; `simp [Finset.mem_image]`;
`afa_tr_reach`. -/
theorem afa_tr_compVerts (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (v : V₁) :
    G₂.compVerts (X.image f) (f v) = (G₁.compVerts X v).image f := by
  ext w
  simp only [MGraph.compVerts, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hr⟩
    exact ⟨a, ⟨ha, (afa_tr_reach G₁ G₂ f φ hf hends X hsurj v a).mp hr⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hr⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (afa_tr_reach G₁ G₂ f φ hf hends X hsurj v a).mpr hr⟩

-- proof of `afa_tr_edgesIn` by claude-haiku (fallback, compile round 3)
/-- Induced edges correspond: for `Y ⊆ X`, `E(G₂[f(Y)]) = φ(E(G₁[Y]))`.
Proof: `ext e₂`; unfold `MGraph.edgesIn`; (→) `hsurj` (ends in
`f(Y) ⊆ f(X)`), then `hends`, `Sym2.mem_map`, `hf`; (←) `hends`,
`Sym2.mem_map`. -/
theorem afa_tr_edgesIn (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (Y : Finset V₁) (hYX : Y ⊆ X) [DecidableEq E₁] :
    G₂.edgesIn (Y.image f) = (G₁.edgesIn Y).image φ := by
  ext e₂
  simp only [MGraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨e₁, rfl⟩ := hsurj e₂ (fun v hv => by
      obtain ⟨a, ha, rfl⟩ := h v hv
      exact Finset.mem_image_of_mem f (hYX ha))
    refine ⟨e₁, ?_, rfl⟩
    intro v hv
    have hfv : f v ∈ G₂.ends (φ e₁) := by
      rw [hends]
      exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨y, hy, hyf⟩ := h (f v) hfv
    rw [← hf hyf]
    exact hy
  · rintro ⟨e₁, he₁, rfl⟩ v hv
    rw [hends] at hv
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hv
    exact ⟨u, he₁ u hu, rfl⟩

-- proof of `afa_tr_excess` by claude-haiku (fallback, compile round 1)
/-- The excess is preserved: `ex(G₂[f(X)]) = ex(G₁[X])`.
Proof: unfold `excess`; edges: `afa_tr_edgesIn` with `Y = X` and
`card_image_of_injective hφ`; vertices: `card_image_of_injective hf`;
components: `afa_numComp_eq_card_comps` on both sides,
`(X.image f).image (G₂.compVerts (X.image f)) = (X.image (G₁.compVerts X)).image (·.image f)`
(`Finset.image_image`, `afa_tr_compVerts`) and `Finset.image_injective hf`. -/
theorem afa_tr_excess (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hφ : Function.Injective φ)
    (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    [DecidableEq E₁] :
    G₂.excess (X.image f) = G₁.excess X := by
  have hcomp : (X.image f).image (G₂.compVerts (X.image f)) =
      (X.image (G₁.compVerts X)).image (fun S => S.image f) := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr (fun v _ => ?_)
    simp only [Function.comp_apply]
    exact afa_tr_compVerts G₁ G₂ f φ hf hends X hsurj v
  unfold MGraph.excess
  rw [afa_numComp_eq_card_comps, afa_numComp_eq_card_comps, hcomp,
    Finset.card_image_of_injective _ (Finset.image_injective hf),
    afa_tr_edgesIn G₁ G₂ f φ hf hends X hsurj X (subset_refl X),
    Finset.card_image_of_injective _ hφ, Finset.card_image_of_injective _ hf]

end Transfer

section Renumber

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The vertex of `V` named `i` in the renumbering of `X`. -/
noncomputable def afaFL (X : Finset V) (i : Fin X.card) : V := (X.equivFin.symm i).1

/-- The edge of `H` named `i` in the renumbering of `E(H[X])`. -/
noncomputable def afaEL (H : MGraph V E) (X : Finset V) (i : Fin (H.edgesIn X).card) : E :=
  ((H.edgesIn X).equivFin.symm i).1

/-- `afaFL X` is injective. -/
theorem afa_FL_injective (X : Finset V) : Function.Injective (afaFL X) :=
  Subtype.val_injective.comp X.equivFin.symm.injective

/-- `afaEL H X` is injective. -/
theorem afa_EL_injective (H : MGraph V E) (X : Finset V) : Function.Injective (afaEL H X) :=
  Subtype.val_injective.comp (H.edgesIn X).equivFin.symm.injective

-- proof of `afa_FL_image_univ` by claude-haiku (fallback, compile round 1)
/-- The renumbered vertices are exactly `X`.
Proof: `ext v`; (→) `(X.equivFin.symm i).2`; (←) `i = X.equivFin ⟨v, hv⟩`,
`Equiv.symm_apply_apply`. -/
theorem afa_FL_image_univ (X : Finset V) : (univ : Finset (Fin X.card)).image (afaFL X) = X := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (X.equivFin.symm i).2
  · intro hv
    exact ⟨X.equivFin ⟨v, hv⟩, by simp [afaFL]⟩

-- proof of `afa_toGraph_ends` by claude-haiku (fallback, compile round 2)
/-- The ends of `afaEL H X i` are the renumbered ends of edge `i`, mapped back.
Proof: `unfold MGraph.toGraph Graph.toM afaFL afaEL`; `simp only`; with
`p = Quot.out (H.ends e)`, `Sym2.map_pair_eq`, `Equiv.symm_apply_apply`, and
`s(p.1, p.2) = H.ends e` (`Quot.out_eq`). -/
theorem afa_toGraph_ends (H : MGraph V E) (X : Finset V) (i : Fin (H.toGraph X).m) :
    H.ends (afaEL H X i) = ((H.toGraph X).toM.ends i).map (afaFL X) := by
  simp only [MGraph.toGraph, Graph.toM, afaFL, afaEL, Equiv.symm_apply_apply, Sym2.map_mk]
  rw [Sym2.mk_fst_out_snd_out]

-- proof of `afa_toGraph_surj` by claude-haiku (fallback, compile round 1)
/-- Every edge of `H` with both ends in `X` is renumbered.
Proof: `e ∈ H.edgesIn X` (`afa_FL_image_univ`); `i = (H.edgesIn X).equivFin ⟨e, he⟩`,
`Equiv.symm_apply_apply`. -/
theorem afa_toGraph_surj (H : MGraph V E) (X : Finset V) (e : E)
    (he : ∀ v ∈ H.ends e, v ∈ (univ : Finset (Fin X.card)).image (afaFL X)) :
    ∃ i : Fin (H.toGraph X).m, afaEL H X i = e := by
  have hX : ∀ v ∈ H.ends e, v ∈ X := by
    intro v hv
    have := he v hv
    rw [afa_FL_image_univ] at this
    exact this
  have hmem : e ∈ H.edgesIn X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩
  refine ⟨(H.edgesIn X).equivFin ⟨e, hmem⟩, ?_⟩
  simp [afaEL]

-- proof of `afa_FL_image_sdiff` by claude-haiku (fallback, compile round 1)
/-- The complement of a local set maps to `X` minus its global image.
Proof: `ext v`; `simp [afaFL, fromLocal, Finset.mem_image]`; injectivity of
`X.equivFin.symm` and `Subtype.val`, and `afa_FL_image_univ`. -/
theorem afa_FL_image_sdiff (X : Finset V) (S : Finset (Fin X.card)) :
    (univ \ S).image (afaFL X) = X \ fromLocal X S := by
  unfold fromLocal
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, afaFL]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(X.equivFin.symm i).2, ?_⟩
    rintro ⟨j, hj, hjeq⟩
    have hji : j = i := X.equivFin.symm.injective (Subtype.ext hjeq)
    subst hji
    exact hi hj
  · rintro ⟨hvX, hnot⟩
    refine ⟨X.equivFin ⟨v, hvX⟩, ?_, by simp⟩
    intro hmem
    exact hnot ⟨X.equivFin ⟨v, hvX⟩, hmem, by simp⟩

-- proof of `afa_toGraph_excess` by claude-haiku (fallback, compile round 1)
/-- The excess is preserved by renumbering.
Proof: `afa_tr_excess` with `G₁ = (H.toGraph X).toM`, `G₂ = H`, `f = afaFL X`,
`φ = afaEL H X`, the set `univ \ S` (`afa_FL_injective`, `afa_EL_injective`,
`afa_toGraph_ends`, and `afa_toGraph_surj` since
`(univ \ S).image f ⊆ univ.image f`); rewrite with `afa_FL_image_sdiff`. -/
theorem afa_toGraph_excess (H : MGraph V E) (X : Finset V) (S : Finset (Fin X.card)) :
    (H.toGraph X).toM.excess (univ \ S) = H.excess (X \ fromLocal X S) := by
  rw [← afa_FL_image_sdiff]
  exact (afa_tr_excess (H.toGraph X).toM H (afaFL X) (afaEL H X) (afa_FL_injective X)
    (afa_EL_injective H X) (afa_toGraph_ends H X) (univ \ S)
    (fun e₂ h => afa_toGraph_surj H X e₂
      (fun v hv => Finset.image_subset_image (Finset.subset_univ _) (h v hv)))).symm

/-- `|fromLocal X S| = |S|`.
Proof: `unfold fromLocal`; `Finset.card_image_of_injective` with `afa_FL_injective`. -/
theorem afa_fromLocal_card (X : Finset V) (S : Finset (Fin X.card)) :
    (fromLocal X S).card = S.card :=
  Finset.card_image_of_injective _ (afa_FL_injective X)

/-- `fromLocal X S ⊆ X`.
Proof: `unfold fromLocal`; an element is `(X.equivFin.symm i).1 ∈ X`. -/
theorem afa_fromLocal_subset (X : Finset V) (S : Finset (Fin X.card)) : fromLocal X S ⊆ X := by
  intro v hv
  unfold fromLocal at hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  exact (X.equivFin.symm i).2

-- proof of `afa_fromLocal_toLocal` by claude-haiku (fallback, compile round 1)
/-- `fromLocal X (toLocal X Y) = Y` for `Y ⊆ X`.
Proof: `ext v`; `simp [fromLocal, toLocal]`; `Equiv.symm_apply_apply`. -/
theorem afa_fromLocal_toLocal (X Y : Finset V) (hYX : Y ⊆ X) :
    fromLocal X (toLocal X Y) = Y := by
  unfold fromLocal toLocal
  rw [Finset.image_image]
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have h2 := (Finset.mem_filter.mp ha).2
    simpa using h2
  · intro hv
    exact Finset.mem_image.mpr ⟨⟨v, hYX hv⟩, by simp [hv], by simp⟩

/-- `|toLocal X Y| = |Y|` for `Y ⊆ X`.
Proof: `afa_fromLocal_card` and `afa_fromLocal_toLocal`. -/
theorem afa_toLocal_card (X Y : Finset V) (hYX : Y ⊆ X) : (toLocal X Y).card = Y.card := by
  rw [← afa_fromLocal_card X (toLocal X Y), afa_fromLocal_toLocal X Y hYX]

-- proof of `afa_toLocal_meets` by claude-haiku (fallback, compile round 1)
/-- A local set `S` meets `toLocal X Q` iff `fromLocal X S` meets `Q`.
Proof: `simp [toLocal, fromLocal]`; an element of `toLocal X Q` is
`X.equivFin ⟨w, hw⟩` with `w ∈ Q`; `Equiv.symm_apply_apply` and
`Equiv.apply_symm_apply`. -/
theorem afa_toLocal_meets (X Q : Finset V) (S : Finset (Fin X.card)) :
    (∃ v ∈ toLocal X Q, v ∈ S) ↔ ∃ v ∈ Q, v ∈ fromLocal X S := by
  constructor
  · rintro ⟨i, hi, hiS⟩
    unfold toLocal at hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨a.1, (Finset.mem_filter.mp ha).2, ?_⟩
    unfold fromLocal
    exact Finset.mem_image.mpr ⟨X.equivFin a, hiS, by simp⟩
  · rintro ⟨v, hvQ, hv⟩
    unfold fromLocal at hv
    obtain ⟨j, hjS, hj⟩ := Finset.mem_image.mp hv
    refine ⟨j, ?_, hjS⟩
    unfold toLocal
    refine Finset.mem_image.mpr ⟨X.equivFin.symm j, ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simp [hj, hvQ]⟩

-- proof of `afa_toLocal_card_le` by claude-haiku (fallback, compile round 1)
/-- `|toLocal X Q| ≤ |Q|`.
Proof: `unfold toLocal`; `card_image_le`, and the filter of `X.attach` injects
into `Q` by `Subtype.val` (`Finset.card_le_card_of_injOn`). -/
theorem afa_toLocal_card_le (X Q : Finset V) : (toLocal X Q).card ≤ Q.card := by
  unfold toLocal
  refine le_trans Finset.card_image_le ?_
  apply Finset.card_le_card_of_injOn (fun v => v.1)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a _ b _ h
    exact Subtype.ext h

end Renumber

/-! ## Counting -/

section Counting

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

-- proof of `afa_family_card_le` by claude-haiku (fallback, compile round 1)
/-- The family `F(G, B)` has at most `(|V| + |E| + 1)^3` sets.
Proof: `unfold MGraph.family`; `card_union_le` twice. (C1): `card_biUnion_le`
over `outComps U B` (at most `|V|` sets: `card_image_le`, `card_le_univ`) of
`card_image_le` of a filter of `NB ×ˢ NB` (`≤ |V|^2`); (C2): `≤ |V| * |V|`;
(C3): `card_image_le`, `≤ |E|`. Then `nlinarith`. -/
theorem afa_family_card_le (H : MGraph V E) (U B : Finset V) :
    (H.family U B).card ≤ (Fintype.card V + Fintype.card E + 1) ^ 3 := by
  unfold MGraph.family
  have hV : ∀ s : Finset V, s.card ≤ Fintype.card V := fun s => Finset.card_le_univ s
  have hE : ∀ s : Finset E, s.card ≤ Fintype.card E := fun s => Finset.card_le_univ s
  have hout : (H.outComps U B).card ≤ Fintype.card V := by
    unfold MGraph.outComps
    exact Finset.card_image_le.trans (hV _)
  have hu : ∀ A B C : Finset (Finset (FSym V E)),
      (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := fun A B C =>
    (Finset.card_union_le (A ∪ B) C).trans
      (add_le_add (Finset.card_union_le A B) le_rfl)
  refine (hu _ _ _).trans ?_
  refine (add_le_add (add_le_add ?_ ?_) ?_ :
    _ ≤ Fintype.card V * (Fintype.card V * Fintype.card V) + Fintype.card V * Fintype.card V
      + Fintype.card E).trans ?_
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card V * Fintype.card V) ?_).trans ?_
    · intro T _
      refine Finset.card_image_le.trans ?_
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hV _) (hV _)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul hout le_rfl
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card V) ?_).trans ?_
    · intro T _
      refine Finset.card_image_le.trans ?_
      exact (Finset.card_filter_le _ _).trans (hV _)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul hout le_rfl
  · exact Finset.card_image_le.trans (hE _)
  · nlinarith [Nat.zero_le (Fintype.card V * Fintype.card E),
      Nat.zero_le (Fintype.card V * Fintype.card V * Fintype.card E),
      Nat.zero_le (Fintype.card V * Fintype.card E * Fintype.card E),
      Nat.zero_le (Fintype.card E * Fintype.card E),
      Nat.zero_le (Fintype.card E * Fintype.card E * Fintype.card E),
      Nat.zero_le (Fintype.card V * Fintype.card V * Fintype.card V),
      Nat.zero_le (Fintype.card V * Fintype.card V), Nat.zero_le (Fintype.card V),
      Nat.zero_le (Fintype.card E)]

-- proof of `afa_biUnion_card_le` by claude-haiku (fallback, compile round 1)
/-- The symbols of a family of sets with at most three elements are at most
three times the number of sets.
Proof: `card_biUnion_le`, then `Finset.sum_le_card_nsmul`. -/
theorem afa_biUnion_card_le {σ : Type} [DecidableEq σ] (F : Finset (Finset σ))
    (hF : ∀ A ∈ F, A.card ≤ 3) : (F.biUnion id).card ≤ 3 * F.card := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 3 ?_).trans ?_
  · intro A hA
    exact hF A hA
  · rw [smul_eq_mul]
    exact le_of_eq (Nat.mul_comm _ _)

-- proof of `afa_hits_card_le` by claude-haiku (fallback, compile round 1)
/-- A family hit by `X` in which every symbol lies in at most `c` sets has at
most `|X| c` sets.
Proof: `F ⊆ X.biUnion (fun x => F.filter (x ∈ ·))` (`hX`); `card_le_card`,
`card_biUnion_le`, `Finset.sum_le_card_nsmul`. -/
theorem afa_hits_card_le {σ : Type} [DecidableEq σ] (F : Finset (Finset σ)) (X : Finset σ)
    (c : ℕ) (hX : HitsAll X F) (hc : ∀ x : σ, (F.filter (fun A => x ∈ A)).card ≤ c) :
    F.card ≤ X.card * c := by
  have hsub : F ⊆ X.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
    intro A hA
    obtain ⟨y, hyA, hyX⟩ := hX A hA
    exact Finset.mem_biUnion.mpr ⟨y, hyX, Finset.mem_filter.mpr ⟨hA, hyA⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ c (fun x _ => hc x)).trans ?_
  rw [smul_eq_mul]

-- proof of `afa_vertsG'_card_le` by claude-haiku (fallback, compile round 1)
/-- `|V(G')| ≤ |B| + Σ_T |T|` over the kept outside components.
Proof: `unfold MGraph.vertsG'`; `card_union_le`, `card_biUnion_le`. -/
theorem afa_vertsG'_card_le (G : MGraph V E) (U B : Finset V) (F' : Finset (Finset (FSym V E))) :
    (G.vertsG' U B F').card ≤ B.card + ∑ T ∈ G.keptComps U B F', T.card := by
  unfold MGraph.vertsG'
  refine (Finset.card_union_le _ _).trans ?_
  exact add_le_add le_rfl Finset.card_biUnion_le

-- proof of `afa_edgesG'_card_le` by claude-haiku (fallback, compile round 1)
/-- `|E(G')| ≤ |kept core| + Σ_T (|E(T)| + |E(T, B)|)`.
Proof: `unfold MGraph.edgesG'`; `card_union_le`, `card_biUnion_le`,
`card_union_le` inside the sum (`Finset.sum_le_sum`). -/
theorem afa_edgesG'_card_le (G : MGraph V E) (U B : Finset V)
    (F' : Finset (Finset (FSym V E))) :
    (G.edgesG' U B F').card ≤ (G.keptCore B F').card +
      ∑ T ∈ G.keptComps U B F', ((G.edgesIn T).card + (G.edgesBetween T B).card) := by
  unfold MGraph.edgesG'
  refine (Finset.card_union_le _ _).trans ?_
  refine add_le_add le_rfl ?_
  refine Finset.card_biUnion_le.trans ?_
  refine Finset.sum_le_sum ?_
  intro T _
  exact Finset.card_union_le _ _

/-- The induced edges of `G'` are at most the edges of its edge type.
Proof: `card_le_univ` and `Fintype.card_coe`. -/
theorem afa_G'_edgesIn_card_le (G : MGraph V E) (U B : Finset V)
    (F' : Finset (Finset (FSym V E))) (X : Finset V) :
    ((G.G' U B F').edgesIn X).card ≤ (G.edgesG' U B F').card := by
  calc ((G.G' U B F').edgesIn X).card ≤ Fintype.card {e // e ∈ G.edgesG' U B F'} :=
        Finset.card_le_univ _
    _ = (G.edgesG' U B F').card := Fintype.card_coe _

-- proof of `afa_G'_size_le` by claude-haiku (fallback, compile round 1)
/-- Size of `G'`: if `G - B` is a forest and every kept outside component has
at most `4q - 1` vertices and at most `q + 1` attachment edges, then
`|V(G')| + |E(G'[V(G')])| ≤ |B| + 9q (|kept core| + |kept components|)`.
Proof: `afa_vertsG'_card_le`, `afa_G'_edgesIn_card_le`, `afa_edgesG'_card_le`;
for a kept `T` (`keptComps ⊆ outComps`, `Finset.filter_subset`),
`|E(T)| + 1 ≤ |T|` (`MGraph.famOutComps_bound` with `r = 0`), so
`|T| + |E(T)| + |E(T, B)| ≤ 9q`; `Finset.sum_le_card_nsmul`,
`Finset.sum_add_distrib`; `nlinarith`/`omega`. -/
theorem afa_G'_size_le (G : MGraph V E) (U B : Finset V) (F' : Finset (Finset (FSym V E)))
    (q : ℕ) (hq : 1 ≤ q) (hB : G.InPi 0 (U \ B))
    (hT : ∀ T ∈ G.keptComps U B F', T.card + 1 ≤ 4 * q ∧ (G.edgesBetween T B).card ≤ q + 1) :
    (G.vertsG' U B F').card + ((G.G' U B F').edgesIn (G.vertsG' U B F')).card ≤
      B.card + 9 * q * ((G.keptCore B F').card + (G.keptComps U B F').card) := by
  have h1 := afa_vertsG'_card_le G U B F'
  have h2 := afa_G'_edgesIn_card_le G U B F' (G.vertsG' U B F')
  have h3 := afa_edgesG'_card_le G U B F'
  have hT' : ∀ T ∈ G.keptComps U B F',
      T.card + ((G.edgesIn T).card + (G.edgesBetween T B).card) ≤ 9 * q := by
    intro T hTm
    obtain ⟨h4, h5⟩ := hT T hTm
    have h6 := G.famOutComps_bound (r := 0) hB (Finset.mem_filter.mp hTm).1
    omega
  have hS : ∑ T ∈ G.keptComps U B F', (T.card + ((G.edgesIn T).card + (G.edgesBetween T B).card))
      ≤ ∑ T ∈ G.keptComps U B F', 9 * q := Finset.sum_le_sum hT'
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hS
  have hk : (G.keptCore B F').card ≤ 9 * q * (G.keptCore B F').card := by
    nlinarith
  nlinarith [hk, hS, h1, h2, h3]

end Counting

/-! ## Real analysis: `s`, the number of trials and `q` -/

section Reals

-- proof of `afa_sfun_ge_one` by claude-haiku (fallback, compile round 1)
/-- `s(x) ≥ 1` for `x ≥ 0`.
Proof: `unfold sfun`; `Real.logb 2 (x + 2) ≥ 1` (`Real.le_logb_iff_rpow_le`,
`x + 2 ≥ 2`); `Real.one_le_sqrt`/`Real.le_sqrt`. -/
theorem afa_sfun_ge_one (x : ℝ) (hx : 0 ≤ x) : 1 ≤ sfun x := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (x + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    rw [Real.rpow_one]
    linarith
  unfold sfun
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (Real.logb 2 (x + 2)) := Real.sqrt_le_sqrt h1

-- proof of `afa_sfun_mono` by claude-haiku (fallback, compile round 1)
/-- `s` is monotone on `x ≥ 0`.
Proof: `unfold sfun`; `Real.sqrt_le_sqrt`, `Real.logb_le_logb_of_le`. -/
theorem afa_sfun_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : sfun x ≤ sfun y := by
  unfold sfun
  apply Real.sqrt_le_sqrt
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

-- proof of `afa_trials_le` by claude-haiku (fallback, compile round 1)
/-- The number of trials is at most `5 · 2^{9k/q}`.
Proof: `Nat.ceil_lt_add_one`; `e^{6k/q} ≤ 2^{9k/q}` since `6 ≤ 9 log 2`
(`Real.exp_le_exp`, `Real.rpow_def_of_pos`, `Real.log_two_gt_d9`); and
`1 ≤ 2^{9k/q}` (`Real.one_le_rpow`). -/
theorem afa_trials_le (k ℓ : ℕ) :
    (afdTrials k ℓ : ℝ) ≤ 5 * (2 : ℝ) ^ (9 * (k : ℝ) / afdQ (k + ℓ)) := by
  have hl : (2/3 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hnn : 0 ≤ (k : ℝ) / afdQ (k + ℓ) := by positivity
  have hyy : 6 * (k : ℝ) / afdQ (k + ℓ) ≤ Real.log 2 * (9 * (k : ℝ) / afdQ (k + ℓ)) := by
    have e1 : 6 * (k : ℝ) / afdQ (k + ℓ) = 6 * ((k : ℝ) / afdQ (k + ℓ)) := by ring
    have e2 : 9 * (k : ℝ) / afdQ (k + ℓ) = 9 * ((k : ℝ) / afdQ (k + ℓ)) := by ring
    rw [e1, e2]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ Real.log 2 - 2 / 3 by linarith) hnn]
  have hexp : Real.exp (6 * (k : ℝ) / afdQ (k + ℓ)) ≤
      (2 : ℝ) ^ (9 * (k : ℝ) / afdQ (k + ℓ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact Real.exp_le_exp.mpr hyy
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (9 * (k : ℝ) / afdQ (k + ℓ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hceil : (afdTrials k ℓ : ℝ) ≤ 4 * Real.exp (6 * (k : ℝ) / afdQ (k + ℓ)) + 1 := by
    unfold afdTrials
    exact (Nat.ceil_lt_add_one (by positivity)).le
  linarith [hceil, hexp, h1]

/-- `log₂ q = afdLogQ κ`. -/
theorem afa_log_afdQ (κ : ℕ) : Nat.log 2 (afdQ κ) = afdLogQ κ := by
  unfold afdQ
  exact Nat.log_pow (by norm_num) _

/-- `2^{2 log₂ q} = q²`. -/
theorem afa_two_pow_j (κ : ℕ) : (2 : ℝ) ^ (2 * Nat.log 2 (afdQ κ)) = (afdQ κ : ℝ) ^ 2 := by
  rw [afa_log_afdQ]
  unfold afdQ
  push_cast
  ring

end Reals

end SubexpDeletion
