module

public import SubexpDeletion.Randomized
public import SubexpDeletion.Proofs.MarkingMain

@[expose] public section

/-!
# The structural trial: generic facts (`prop:pd-trial`, `prop:afd-trial`)

Facts about `trialLoop` / `structTrial`, `markOf`, `readTape` and `tapeProb`
(`SubexpDeletion/Randomized.lean`) that hold for every `q, r, e`, stopping
test `stop` and prefix `pre`, so that both `pd_trial` (`r = 1`, `e = 0`) and
`afd_trial` (`r = 0`, `e = ℓ`) can use them.

## Overview

* Addresses: `addr` is injective, so the two draws of round `c`
  (`addr (pre ++ [c, 0])`, `addr (pre ++ [c, 1])`) are distinct from each
  other and from the draws of every other round.
* Tapes: counting lemmas for the uniform finite type `Tape T`: one cell takes
  each value equally often (`rtr_card_cell`), two cells at distinct addresses
  are independent (`rtr_card_two_cells`), and two events that read disjoint
  sets of addresses are independent (`rtr_card_indep`).
* One round of `trialLoop`, in closed form (`rtr_eval_succ`), with the drawn
  vertex `rtrPickO` (a pure function of the tape).
* Soundness for every tape (`rtr_struct_sound`).
* Locality: the run from `D` reads only the addresses of rounds `≥ |D|`
  (`rtr_loop_local`).
* Probability: if every round, while `D ⊆ S0`, draws a vertex of `S0` on at
  least a `p` fraction of the tapes (`hstep`), and a budget-exhausting
  `D ⊆ S0` passes `stop` (`hsol`), then the trial is good (a solution, or a
  tuple with `D ⊆ S0`) on at least a `p^k` fraction (`rtr_struct_prob`).
* The fraction of tapes on which a round draws an `S`-vertex is at least
  `1 - (1/m) Σ_i b_i / a_i` (`rtr_pick_prob`, `rtr_pick_prob_markOf`), the
  quantity bounded by `sampling_prob`.
* `markOf` meets `MarkValid` when `G[X] ∈ Π_r` and `X ∩ A = ∅`
  (`rtr_markOf_valid`, from `MGraph.Proved.marking` on the subgraph of `G`
  with the edges inside `X ∪ A`).
* The tape length `rtrT0 G pre k` is long enough for every draw.
-/

open Finset Algolean.Algorithms Cslib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

open Classical

/-! ## Definitions -/

/-- The end in `A` of an edge `ed` (as chosen by `trialLoop`): the first end
of `(G.ends ed).out` if it is in `A`, the second otherwise. -/
noncomputable def rtrEndA (G : Graph) (A : Finset (Fin G.n)) (ed : Fin G.m) : Fin G.n :=
  if (G.ends ed).out.1 ∈ A then (G.ends ed).out.1 else (G.ends ed).out.2

/-- Witness number `i` of a marking (`∅` if `i ≥ m`), as `trialLoop` reads it. -/
def rtrWit {n : ℕ} (o : MarkOut n) (i : ℕ) : Finset (Fin n) := (List.ofFn o.W).getD i ∅

/-- The attachment edges of `W` to `A`, as a list. -/
noncomputable def rtrList (G : Graph) (A W : Finset (Fin G.n)) : List (Fin G.m) :=
  (G.toM.edgesBetween W A).toList

/-- The number of attachment edges of witness `i` (`0` if `i ≥ m`). -/
noncomputable def rtrLen (G : Graph) (A : Finset (Fin G.n)) (o : MarkOut G.n) (i : ℕ) : ℕ :=
  (rtrList G A (rtrWit o i)).length

/-- The two indices drawn in round `c`: the witness `i` (address
`addr (pre ++ [c, 0])`, range `m - 1`) and the edge `j` of witness `i`
(address `addr (pre ++ [c, 1])`, range `rtrLen i - 1`). -/
noncomputable def rtrIdx (G : Graph) (A : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) {T : ℕ} (ρ : Tape T) : ℕ × ℕ :=
  ((readTape ρ (addr (pre ++ [c, 0])) (o.m - 1)).val,
   (readTape ρ (addr (pre ++ [c, 1]))
      ((rtrList G A (rtrWit o (readTape ρ (addr (pre ++ [c, 0])) (o.m - 1)).val)).length - 1)).val)

/-- The vertex drawn in round `c` (marking `o`, `A = A₀ \ D`), or `none` if the
drawn edge index is out of range. -/
noncomputable def rtrPickO (G : Graph) (A : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) {T : ℕ} (ρ : Tape T) : Option (Fin G.n) :=
  ((rtrList G A (rtrWit o (rtrIdx G A o c pre ρ).1))[(rtrIdx G A o c pre ρ).2]?).map (rtrEndA G A)

/-- Index `j` of witness `i` gives an edge whose end in `A` is in `S`. -/
def rtrGoodAt (G : Graph) (A S : Finset (Fin G.n)) (o : MarkOut G.n) (i j : ℕ) : Prop :=
  ∃ ed, (rtrList G A (rtrWit o i))[j]? = some ed ∧ rtrEndA G A ed ∈ S

/-- The good index pairs `(i, j)`: `i < m`, `j < G.m` and `rtrGoodAt`. -/
noncomputable def rtrGoodPairs (G : Graph) (A S : Finset (Fin G.n)) (o : MarkOut G.n) :
    Finset (ℕ × ℕ) :=
  ((range o.m) ×ˢ (range G.m)).filter (fun x => rtrGoodAt G A S o x.1 x.2)

/-- A good outcome of the trial for the solution `S0`: a solution, or a tuple
with `D ⊆ S0` (the event of `prop:pd-trial`). -/
def rtrGood {n : ℕ} (S0 : Finset (Fin n)) : TrialRes n → Prop
  | .sol _ => True
  | .tuple D _ => D ⊆ S0
  | .fail => False

/-- What every run of `trialLoop` from `D ⊆ A₀`, `|D| ≤ k` returns: a
solution `D ⊆ A₀` with `|D| ≤ k` passing `stop`, or a tuple `(D, B)` with
`D ⊆ A₀`, `|D| < k`, `B = (A₀ \ D) ∪ Z` for the marking at `D`, which has at
most `q (k + |A₀ \ D| + e)` witnesses. -/
def rtrSoundRes (G : Graph) (U A0 : Finset (Fin G.n)) (k q r e : ℕ)
    (stop : Finset (Fin G.n) → Prop) : TrialRes G.n → Prop
  | .sol D => D ⊆ A0 ∧ D.card ≤ k ∧ stop D
  | .tuple D B => D ⊆ A0 ∧ D.card < k ∧
      B = (A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) r q).Z ∧
      (markOf G (U \ A0) (A0 \ D) r q).m ≤ q * (k + (A0 \ D).card + e)
  | .fail => True

/-- Set the cell `(p, n)` of a tape to the value `v` (mod `n + 1`). -/
def rtrSet {T : ℕ} (p n v : ℕ) (ρ : Tape T) : Tape T :=
  fun p' n' => if p'.val = p ∧ n'.val = n then ⟨v % (n'.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ else ρ p' n'

/-- The tape that agrees with `ρ` at the addresses in `s` and with `ρ'`
elsewhere. -/
def rtrMix {T : ℕ} (s : Finset ℕ) (ρ ρ' : Tape T) : Tape T :=
  fun p n => if p.val ∈ s then ρ p n else ρ' p n

/-- A tape length that covers every draw of `structTrial G U A₀ k q r e stop pre`:
the addresses of rounds `0, …, k`, the witness ranges (`m ≤ n`) and the edge
ranges (`≤ G.m`). -/
def rtrT0 (G : Graph) (pre : List ℕ) (k : ℕ) : ℕ :=
  (∑ j ∈ range (k + 1), (addr (pre ++ [j, 0]) + addr (pre ++ [j, 1]))) + G.n + G.m + 1

/-- The subgraph of `G` with the edges inside `Y` (same vertices). -/
def rtrSub (G : Graph) (Y : Finset (Fin G.n)) :
    MGraph (Fin G.n) {e : Fin G.m // e ∈ G.toM.edgesIn Y} :=
  ⟨fun e => G.ends e.1⟩

/-! ## Addresses -/

/-- `addr` is injective.
Proof: induction on the first list (`l₁`), cases on the second; `addr [] = 0`
and `addr (a :: l) = Nat.pair a (addr l) + 1 ≠ 0`; for two conses, cancel the
`+ 1`, then `Nat.pair` is injective (`Nat.pair_eq_pair`), use the IH. -/
theorem rtr_addr_injective : Function.Injective addr := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; cases l₂ with
    | nil => rfl
    | cons b l => simp [addr] at h
  | cons a l ih => intro l₂ h; cases l₂ with
    | nil => simp [addr] at h
    | cons b l' =>
      simp only [addr, List.foldr_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
      rw [h1, ih h2]

/-- The two addresses of one round differ from each other and from those of
other rounds: `addr (pre ++ [j, b]) = addr (pre ++ [j', b'])` forces `j = j'`
and `b = b'`.
Proof: `rtr_addr_injective` gives `pre ++ [j, b] = pre ++ [j', b']`;
`List.append_cancel_left` gives `[j, b] = [j', b']`; `simp` / `List.cons.inj`. -/
theorem rtr_addr_eq_iff (pre : List ℕ) (j b j' b' : ℕ) :
    addr (pre ++ [j, b]) = addr (pre ++ [j', b']) ↔ j = j' ∧ b = b' := by
  constructor
  · intro h
    have := List.append_cancel_left (rtr_addr_injective h)
    simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## Tapes: counting -/

/-- There is at least one tape. Proof: `Fintype.card_pos` (the constant-`0`
tape `fun _ _ => 0` is an element). -/
theorem rtr_card_tape_pos (T : ℕ) : 0 < Fintype.card (Tape T) := by
  exact Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩

/-- A tape fraction from a count: if `c · |Tape T| ≤ #{ρ | P ρ}` then
`c ≤ tapeProb T P`.
Proof: `unfold tapeProb`; `rw [le_div_iff₀]` with `rtr_card_tape_pos` cast to `ℝ`. -/
theorem rtr_le_tapeProb (T : ℕ) (P : Tape T → Prop) (c : ℝ)
    (h : c * (Fintype.card (Tape T) : ℝ) ≤ ((univ.filter P).card : ℝ)) :
    c ≤ tapeProb T P := by
  unfold tapeProb
  rw [le_div_iff₀ (by exact_mod_cast rtr_card_tape_pos T)]
  convert h using 3

/-- Reading the cell that `rtrSet` wrote. Proof: `unfold readTape rtrSet`;
`rw [dif_pos ⟨hp, hn⟩]`; `simp`; the value has `val = v % (n+1) = v`
(`Nat.mod_eq_of_lt`). -/
theorem rtr_read_set {T : ℕ} (ρ : Tape T) (p n v : ℕ) (hp : p < T) (hn : n < T) (hv : v ≤ n) :
    (readTape (rtrSet p n v ρ) p n).val = v := by
  simp [readTape, rtrSet, hp, hn, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv)]

/-- `rtrSet` leaves the other cells unchanged. Proof: `unfold readTape rtrSet`;
`split_ifs`; the inner `if` is false since `(p', n') ≠ (p, n)`. -/
theorem rtr_read_set_ne {T : ℕ} (ρ : Tape T) (p n v p' n' : ℕ) (h : p' ≠ p ∨ n' ≠ n) :
    readTape (rtrSet p n v ρ) p' n' = readTape ρ p' n' := by
  unfold readTape rtrSet
  split_ifs with h1 h2
  · simp only at h2; omega
  · rfl
  · rfl

/-- Setting a cell twice: the second write wins.
Proof: `funext p' n'`; `unfold rtrSet`; `split_ifs <;> rfl`. -/
theorem rtr_set_set {T : ℕ} (ρ : Tape T) (p n v v' : ℕ) :
    rtrSet p n v (rtrSet p n v' ρ) = rtrSet p n v ρ := by
  funext p' n'; unfold rtrSet; split_ifs <;> rfl

/-- Writing the value a cell already has changes nothing.
Proof: `funext p' n'`; `unfold rtrSet`; `split_ifs with h`; in the `if` case,
`obtain ⟨rfl, rfl⟩`-style rewrite `p' = ⟨p, _⟩`, `n' = ⟨n, _⟩` (`Fin.ext`)
and use `hv` with `readTape`'s `dif_pos` and `Fin.ext` / `Fin.cast_val_eq_self`. -/
theorem rtr_set_self {T : ℕ} (ρ : Tape T) (p n v : ℕ) (hp : p < T) (hn : n < T)
    (hv : (readTape ρ p n).val = v) : rtrSet p n v ρ = ρ := by
  funext p' n'
  unfold rtrSet
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have e1 : p' = ⟨p, hp⟩ := Fin.ext h1
    have e2 : n' = ⟨n, hn⟩ := Fin.ext h2
    subst e1 e2
    simp only [readTape, hp, hn, and_self, dite_true] at hv
    ext
    simp [← hv, Nat.mod_eq_of_lt (ρ _ _).is_lt]
  · rfl

/-- All values of one cell are equally frequent.
Proof: `Finset.card_bij'` with `rtrSet p n v'` and its inverse `rtrSet p n v`;
membership by `rtr_read_set`; the two round trips by `rtr_set_set` and
`rtr_set_self`. -/
theorem rtr_cell_fiber_eq {T : ℕ} (p n v v' : ℕ) (hp : p < T) (hn : n < T) (hv : v ≤ n)
    (hv' : v' ≤ n) :
    (univ.filter (fun ρ : Tape T => (readTape ρ p n).val = v)).card =
      (univ.filter (fun ρ : Tape T => (readTape ρ p n).val = v')).card := by
  refine card_bij' (fun ρ _ => rtrSet p n v' ρ) (fun ρ _ => rtrSet p n v ρ) ?_ ?_ ?_ ?_
  · intro ρ _; simp only [mem_filter, mem_univ, true_and]; exact rtr_read_set ρ p n v' hp hn hv'
  · intro ρ _; simp only [mem_filter, mem_univ, true_and]; exact rtr_read_set ρ p n v hp hn hv
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    rw [rtr_set_set, rtr_set_self ρ p n v hp hn hρ]
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    rw [rtr_set_set, rtr_set_self ρ p n v' hp hn hρ]

/-- One cell is uniform: each of its `n + 1` values occurs on `|Tape T| / (n+1)` tapes.
Proof: `Finset.card_eq_sum_card_fiberwise` with `f ρ = (readTape ρ p n).val`
mapping `univ` into `range (n + 1)` (`Fin.is_lt`); every fiber has the size of
the fiber of `v` (`rtr_cell_fiber_eq`); `sum_const`, `card_range`. -/
theorem rtr_card_cell {T : ℕ} (p n v : ℕ) (hp : p < T) (hn : n < T) (hv : v ≤ n) :
    (univ.filter (fun ρ : Tape T => (readTape ρ p n).val = v)).card * (n + 1) =
      Fintype.card (Tape T) := by
  have h : Fintype.card (Tape T) = ∑ w ∈ range (n + 1),
      (univ.filter (fun ρ : Tape T => (readTape ρ p n).val = w)).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun ρ : Tape T => (readTape ρ p n).val)
      (t := range (n + 1)) (fun ρ _ => mem_range.mpr (readTape ρ p n).is_lt)]
  rw [h, Finset.sum_congr rfl (g := fun _ => (univ.filter (fun ρ : Tape T =>
    (readTape ρ p n).val = v)).card)]
  · simp [mul_comm]
  · intro w hw
    rw [mem_range] at hw
    exact rtr_cell_fiber_eq p n w v hp hn (by omega) hv

/-- Reading a mixed tape at an address of `s`. Proof: `unfold readTape rtrMix`;
`split_ifs`; `simp_all`. -/
theorem rtr_read_mix_mem {T : ℕ} (s : Finset ℕ) (ρ ρ' : Tape T) (p n : ℕ) (hp : p ∈ s) :
    readTape (rtrMix s ρ ρ') p n = readTape ρ p n := by
  unfold readTape rtrMix; split_ifs <;> simp_all

/-- Reading a mixed tape at an address outside `s`. Proof: as `rtr_read_mix_mem`. -/
theorem rtr_read_mix_not_mem {T : ℕ} (s : Finset ℕ) (ρ ρ' : Tape T) (p n : ℕ) (hp : p ∉ s) :
    readTape (rtrMix s ρ ρ') p n = readTape ρ' p n := by
  unfold readTape rtrMix; split_ifs <;> simp_all

/-- Mixing back. Proof: `funext p n`; `unfold rtrMix`; `split_ifs <;> rfl`. -/
theorem rtr_mix_mix {T : ℕ} (s : Finset ℕ) (ρ ρ' : Tape T) :
    rtrMix s (rtrMix s ρ ρ') (rtrMix s ρ' ρ) = ρ := by
  funext p n; unfold rtrMix; split_ifs <;> rfl

/-- Independence: if `E₁` reads only the addresses in `s` and `E₂` only those
outside `s`, then `#(E₁ ∩ E₂) · |Tape| = #E₁ · #E₂`.
Proof: `#E₁ · #E₂ = #(E₁ ×ˢ E₂)` (`card_product`) and
`#(E₁ ∩ E₂) · |Tape| = #((E₁ ∩ E₂) ×ˢ univ)`; the bijection
`(ρ₁, ρ₂) ↦ (rtrMix s ρ₁ ρ₂, rtrMix s ρ₂ ρ₁)` with inverse of the same form
(`Finset.card_bij'`, round trips by `rtr_mix_mix`); `rtrMix s ρ₁ ρ₂` is in `E₁`
by `h₁` and `rtr_read_mix_mem`, in `E₂` by `h₂` and `rtr_read_mix_not_mem`;
conversely `rtrMix s σ τ ∈ E₁` for `σ ∈ E₁` and `rtrMix s τ σ ∈ E₂` for `σ ∈ E₂`. -/
theorem rtr_card_indep {T : ℕ} (s : Finset ℕ) (E₁ E₂ : Tape T → Prop)
    (h₁ : ∀ ρ ρ' : Tape T, (∀ p ∈ s, ∀ n, readTape ρ p n = readTape ρ' p n) → (E₁ ρ ↔ E₁ ρ'))
    (h₂ : ∀ ρ ρ' : Tape T, (∀ p, p ∉ s → ∀ n, readTape ρ p n = readTape ρ' p n) →
      (E₂ ρ ↔ E₂ ρ')) :
    (univ.filter (fun ρ => E₁ ρ ∧ E₂ ρ)).card * Fintype.card (Tape T) =
      (univ.filter E₁).card * (univ.filter E₂).card := by
  have m1 : ∀ ρ ρ' : Tape T, E₁ ρ → E₁ (rtrMix s ρ ρ') := fun ρ ρ' h =>
    (h₁ ρ (rtrMix s ρ ρ') (fun p hp n => (rtr_read_mix_mem s ρ ρ' p n hp).symm)).mp h
  have m2 : ∀ ρ ρ' : Tape T, E₂ ρ' → E₂ (rtrMix s ρ ρ') := fun ρ ρ' h =>
    (h₂ ρ' (rtrMix s ρ ρ') (fun p hp n => (rtr_read_mix_not_mem s ρ ρ' p n hp).symm)).mp h
  rw [← card_univ, ← card_product, ← card_product]
  refine card_nbij' (fun x => (rtrMix s x.1 x.2, rtrMix s x.2 x.1))
    (fun x => (rtrMix s x.1 x.2, rtrMix s x.2 x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true] at h ⊢
    exact ⟨m1 _ _ h.1, m2 b a h.2⟩
  · rintro ⟨a, b⟩ h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true] at h ⊢
    exact ⟨m1 _ _ h.1, m2 _ _ h.2⟩
  · rintro ⟨a, b⟩ _; simp [rtr_mix_mix]
  · rintro ⟨a, b⟩ _; simp [rtr_mix_mix]

/-- Two cells at distinct addresses are independent and uniform.
Proof: `rtr_card_indep` with `s = {p₀}`, `E₁ = (cell p₀ n₀ = i)`,
`E₂ = (cell p₁ n₁ = j)` (the hypotheses by rewriting with the agreement, using
`p₁ ∉ {p₀}`); multiply by `(n₀+1)(n₁+1)`, use `rtr_card_cell` twice and cancel
`|Tape| > 0` (`rtr_card_tape_pos`, `Nat.eq_of_mul_eq_mul_right`). -/
theorem rtr_card_two_cells {T : ℕ} (p₀ n₀ i p₁ n₁ j : ℕ) (hne : p₀ ≠ p₁)
    (hp₀ : p₀ < T) (hn₀ : n₀ < T) (hp₁ : p₁ < T) (hn₁ : n₁ < T) (hi : i ≤ n₀) (hj : j ≤ n₁) :
    (univ.filter (fun ρ : Tape T =>
        (readTape ρ p₀ n₀).val = i ∧ (readTape ρ p₁ n₁).val = j)).card * ((n₀ + 1) * (n₁ + 1)) =
      Fintype.card (Tape T) := by
  have h := rtr_card_indep {p₀} (fun ρ : Tape T => (readTape ρ p₀ n₀).val = i)
    (fun ρ : Tape T => (readTape ρ p₁ n₁).val = j)
    (fun ρ ρ' hag => by rw [hag p₀ (mem_singleton_self _) n₀])
    (fun ρ ρ' hag => by rw [hag p₁ (by simpa using hne.symm) n₁])
  have h1 := rtr_card_cell p₀ n₀ i hp₀ hn₀ hi (T := T)
  have h2 := rtr_card_cell p₁ n₁ j hp₁ hn₁ hj (T := T)
  have hpos := rtr_card_tape_pos T
  have h' : (univ.filter (fun ρ : Tape T =>
        (readTape ρ p₀ n₀).val = i ∧ (readTape ρ p₁ n₁).val = j)).card * Fintype.card (Tape T) =
      (univ.filter (fun ρ : Tape T => (readTape ρ p₀ n₀).val = i)).card *
        (univ.filter (fun ρ : Tape T => (readTape ρ p₁ n₁).val = j)).card := by
    convert h using 3 <;> (ext ρ; simp)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc _ = (univ.filter (fun ρ : Tape T =>
        (readTape ρ p₀ n₀).val = i ∧ (readTape ρ p₁ n₁).val = j)).card * Fintype.card (Tape T)
          * ((n₀ + 1) * (n₁ + 1)) := by ring
    _ = _ := by rw [h']; nth_rw 2 [← h1]; rw [← h2]; ring

/-! ## One round of the trial -/

/-- `draw` under `withTape` reads the tape. -/
theorem rtr_eval_draw (M : Model DelOps ℕ) {T : ℕ} (ρ : Tape T) (p n : ℕ) :
    (draw (Q := DelOps) p n).eval (withTape M ρ) = readTape ρ p n := rfl

/-- Out of fuel, the loop fails. -/
theorem rtr_eval_zero (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k q r e : ℕ)
    (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) (D : Finset (Fin G.n)) {T : ℕ}
    (ρ : Tape T) : (trialLoop G U A0 k q r e stop pre 0 D).eval (withTape M ρ) = .fail := rfl

/-- One round of `trialLoop`, evaluated on the tape `ρ`. -/
theorem rtr_eval_succ (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n)) (k q r e : ℕ)
    (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) (fuel : ℕ) (D : Finset (Fin G.n))
    {T : ℕ} (ρ : Tape T) :
    (trialLoop G U A0 k q r e stop pre (fuel + 1) D).eval (withTape M ρ) =
      if k - D.card = 0 then (if stop D then .sol D else .fail)
      else if q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) r q).m then
        match rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ with
        | none => .fail
        | some y => (trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval (withTape M ρ)
      else .tuple D ((A0 \ D) ∪ (markOf G (U \ A0) (A0 \ D) r q).Z) := by
  simp only [trialLoop, Prog.eval_bind]
  split_ifs with h1 h2 h3
  · simp
  · simp
  · simp only [Prog.eval_bind, rtr_eval_draw, rtrPickO, rtrIdx, rtrList, rtrWit]
    split
    · next h => rw [h]; rfl
    · next ed h => rw [h]; rfl
  · simp

-- proof of `rtr_endA_spec` by claude-haiku (fallback, compile round 1)
/-- The end in `A` of an attachment edge: if `W ∩ A = ∅` and `ed ∈ E(W, A)`,
then `rtrEndA G A ed ∈ A` and the other end is in `W`.
Proof: from `mem_edgesBetween` (`unfold MGraph.edgesBetween; simp`) get
`G.ends ed = s(x, a)` with `x ∈ W`, `a ∈ A`; `(G.ends ed).out` is `(x, a)` or
`(a, x)` (`Sym2.out_fst_mem`, `Sym2.mem_iff`, or `Quot.out_eq`); since
`x ∉ A`, `rtrEndA = a` in both cases. -/
theorem rtr_endA_spec (G : Graph) (W A : Finset (Fin G.n)) (hWA : Disjoint W A) (ed : Fin G.m)
    (hed : ed ∈ G.toM.edgesBetween W A) :
    rtrEndA G A ed ∈ A ∧ ∃ x ∈ W, G.ends ed = s(x, rtrEndA G A ed) := by
  unfold MGraph.edgesBetween at hed
  simp only [mem_filter, mem_univ, true_and] at hed
  obtain ⟨x, hx, a, ha, he⟩ := hed
  change G.ends ed = s(x, a) at he
  have hxA : x ∉ A := Finset.disjoint_left.mp hWA hx
  have hmem : rtrEndA G A ed = a := by
    unfold rtrEndA
    rw [he]
    have hq : s((s(x, a)).out.1, (s(x, a)).out.2) = s(x, a) := Quot.out_eq _
    rcases Sym2.eq_iff.mp hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]
      simp [hxA]
    · rw [h3, h4]
      simp [ha]
  refine ⟨?_, x, hx, ?_⟩
  · rw [hmem]; exact ha
  · rw [hmem]; exact he

/-- The end in `A` of any edge of `E(W, A)` is in `A` (no disjointness needed).
Proof: `G.ends ed = s(x, a)` with `a ∈ A`; if `out.1 ∈ A` done; otherwise
`out.1 ≠ a`, and `out.2` is the other end of `s(x, a)`, which is `a`
(`Sym2.mem_iff` on `Sym2.out_fst_mem`/`out_snd_mem`, `Sym2.mk_eq_mk_iff` / `Quot.out_eq`). -/
theorem rtr_endA_mem (G : Graph) (W A : Finset (Fin G.n)) (ed : Fin G.m)
    (hed : ed ∈ G.toM.edgesBetween W A) : rtrEndA G A ed ∈ A := by
  unfold MGraph.edgesBetween at hed
  simp only [mem_filter, mem_univ, true_and] at hed
  obtain ⟨x, hx, a, ha, he⟩ := hed
  change G.ends ed = s(x, a) at he
  unfold rtrEndA
  split_ifs with h
  · exact h
  · rw [he] at h ⊢
    have hq : s((s(x, a)).out.1, (s(x, a)).out.2) = s(x, a) := Quot.out_eq _
    rcases Sym2.eq_iff.mp hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h4.symm ▸ ha
    · exact absurd (by rw [h3]; exact ha) h

/-- The drawn vertex is in `A`.
Proof: `unfold rtrPickO` and `Option.map_eq_some_iff`: `L[j]? = some ed` gives
`ed ∈ L` (`List.mem_of_getElem?`), i.e. `ed ∈ edgesBetween W A`
(`Finset.mem_toList`); `rtr_endA_mem`. -/
theorem rtr_pickO_mem (G : Graph) (A : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ) (pre : List ℕ)
    {T : ℕ} (ρ : Tape T) (y : Fin G.n) (h : rtrPickO G A o c pre ρ = some y) : y ∈ A := by
  unfold rtrPickO at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨ed, hed, rfl⟩ := h
  have hmem := List.mem_of_getElem? hed
  unfold rtrList at hmem
  rw [Finset.mem_toList] at hmem
  exact rtr_endA_mem G _ A ed hmem

/-- The drawn vertex depends only on the two addresses of round `c`.
Proof: `unfold rtrPickO rtrIdx`; rewrite with `h0` and `h1` (`simp only [h0, h1]`). -/
theorem rtr_pickO_local (G : Graph) (A : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) {T : ℕ} (ρ ρ' : Tape T)
    (h0 : ∀ n, readTape ρ (addr (pre ++ [c, 0])) n = readTape ρ' (addr (pre ++ [c, 0])) n)
    (h1 : ∀ n, readTape ρ (addr (pre ++ [c, 1])) n = readTape ρ' (addr (pre ++ [c, 1])) n) :
    rtrPickO G A o c pre ρ = rtrPickO G A o c pre ρ' := by
  unfold rtrPickO rtrIdx
  rw [h0 (o.m - 1), h1]

/-! ## Soundness -/

/-- Soundness of the loop for every tape, by induction on `fuel`
(generalising `D`): `fuel = 0` fails (`rtr_eval_zero`); otherwise
`rtr_eval_succ` and split: `k - |D| = 0` gives `|D| = k` or failure; a draw
`some y` has `y ∈ A₀ \ D` (`rtr_pickO_mem`), so `insert y D ⊆ A₀` and
`|insert y D| = |D| + 1 ≤ k`, then the IH; the tuple case is immediate
(`|D| < k` from `k - |D| ≠ 0`, `not_lt` for the witness bound). -/
theorem rtr_loop_sound (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) {T : ℕ} (ρ : Tape T) :
    ∀ (fuel : ℕ) (D : Finset (Fin G.n)), D ⊆ A0 → D.card ≤ k →
      rtrSoundRes G U A0 k q r e stop
        ((trialLoop G U A0 k q r e stop pre fuel D).eval (withTape M ρ)) := by
  intro fuel
  induction fuel with
  | zero => intro D _ _; rw [rtr_eval_zero]; trivial
  | succ fuel ih =>
    intro D hD hDk
    rw [rtr_eval_succ]
    split_ifs with h1 h2 h3
    · exact ⟨hD, hDk, h2⟩
    · trivial
    · split
      · trivial
      · next y hy =>
        have hyA := rtr_pickO_mem G _ _ _ _ ρ y hy
        rw [mem_sdiff] at hyA
        apply ih
        · exact insert_subset hyA.1 hD
        · rw [card_insert_of_notMem hyA.2]; omega
    · exact ⟨hD, by omega, rfl, by omega⟩

/-- Soundness of the structural trial for every tape: `rtr_loop_sound` with
`fuel = k + 2`, `D = ∅`. -/
theorem rtr_struct_sound (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) {T : ℕ} (ρ : Tape T) :
    rtrSoundRes G U A0 k q r e stop
      ((structTrial G U A0 k q r e stop pre).eval (withTape M ρ)) :=
  rtr_loop_sound M G U A0 k q r e stop pre ρ (k + 2) ∅ (empty_subset _) (by simp)

/-! ## Locality -/

/-- The run from `D` reads only the addresses of rounds `j ≥ |D|`.
Proof: induction on `fuel` generalising `D`; `rtr_eval_succ` on both sides;
the draws agree by `rtr_pickO_local` (round `|D|`); after `some y` apply the
IH to `insert y D`, whose card is `≥ |D|` (`card_le_card (subset_insert _ _)`). -/
theorem rtr_loop_local (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) {T : ℕ} :
    ∀ (fuel : ℕ) (D : Finset (Fin G.n)) (ρ ρ' : Tape T),
      (∀ j, D.card ≤ j → ∀ b n,
        readTape ρ (addr (pre ++ [j, b])) n = readTape ρ' (addr (pre ++ [j, b])) n) →
      (trialLoop G U A0 k q r e stop pre fuel D).eval (withTape M ρ) =
        (trialLoop G U A0 k q r e stop pre fuel D).eval (withTape M ρ') := by
  intro fuel
  induction fuel with
  | zero => intro D ρ ρ' _; rfl
  | succ fuel ih =>
    intro D ρ ρ' h
    rw [rtr_eval_succ, rtr_eval_succ,
      rtr_pickO_local G _ _ _ _ ρ ρ' (fun n => h D.card le_rfl 0 n)
        (fun n => h D.card le_rfl 1 n)]
    split_ifs
    · rfl
    · rfl
    · split
      · rfl
      · next y _ =>
        exact ih _ ρ ρ' (fun j hj b n =>
          h j ((card_le_card (subset_insert y D)).trans hj) b n)
    · rfl

/-! ## Probability -/

/-- The good event at `fuel + 1` contains, for every vertex `y` of
`(S₀ ∩ A₀) \ D`, the tapes that draw `y` and are good from `insert y D` at
`fuel`; these events are disjoint (different `y`).
Proof: the left side is `#(univ.filter (∃ y ∈ (S₀ ∩ A₀) \ D, …))` by
`card_biUnion` (disjoint since `rtrPickO` has one value); this set is inside
the good event: `rtr_eval_succ` with `hk`, `hm` and the draw `some y`. -/
theorem rtr_good_split (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) (S0 : Finset (Fin G.n))
    (T fuel : ℕ) (D : Finset (Fin G.n)) (hk : k - D.card ≠ 0)
    (hm : q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) r q).m) :
    ∑ y ∈ (S0 ∩ A0) \ D, (univ.filter (fun ρ : Tape T =>
        rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y ∧
        rtrGood S0 ((trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval
          (withTape M ρ)))).card ≤
      (univ.filter (fun ρ : Tape T => rtrGood S0
        ((trialLoop G U A0 k q r e stop pre (fuel + 1) D).eval (withTape M ρ)))).card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro ρ hρ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hρ ⊢
    obtain ⟨y, -, h1, h2⟩ := hρ
    rw [rtr_eval_succ]
    simp only [hk, hm, ite_false, ite_true, h1]
    exact h2
  · intro y _ y' _ hyy'
    rw [Function.onFun, disjoint_left]
    intro ρ h1 h2
    rw [mem_filter] at h1 h2
    exact hyy' (Option.some_injective _ (h1.2.1.symm.trans h2.2.1))

/-- The draw of round `|D|` and the run from `insert y D` (`y ∉ D`) are
independent.
Proof: `rtr_card_indep` with `s = {addr (pre ++ [|D|, 0]), addr (pre ++ [|D|, 1])}`:
the draw reads only `s` (`rtr_pickO_local`); the run from `insert y D` reads only rounds `j ≥ |D| + 1`
(`rtr_loop_local`, `card_insert_of_notMem`), whose addresses are not in `s`
(`rtr_addr_eq_iff`). -/
theorem rtr_pick_indep (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) (S0 : Finset (Fin G.n))
    (T fuel : ℕ) (D : Finset (Fin G.n)) (y : Fin G.n) (hy : y ∉ D) :
    (univ.filter (fun ρ : Tape T =>
        rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y ∧
        rtrGood S0 ((trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval
          (withTape M ρ)))).card * Fintype.card (Tape T) =
      (univ.filter (fun ρ : Tape T =>
        rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card *
      (univ.filter (fun ρ : Tape T => rtrGood S0
        ((trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval (withTape M ρ)))).card := by
  have h := rtr_card_indep {addr (pre ++ [D.card, 0]), addr (pre ++ [D.card, 1])}
    (fun ρ : Tape T => rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)
    (fun ρ : Tape T => rtrGood S0
        ((trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval (withTape M ρ)))
    (fun ρ ρ' hag => by
      rw [rtr_pickO_local G _ _ _ _ ρ ρ' (hag _ (by simp)) (hag _ (by simp))])
    (fun ρ ρ' hag => by
      rw [rtr_loop_local M G U A0 k q r e stop pre fuel (insert y D) ρ ρ' (fun j hj b n => ?_)]
      apply hag
      rw [card_insert_of_notMem hy] at hj
      simp only [mem_insert, mem_singleton, rtr_addr_eq_iff, not_or]
      omega)
  convert h using 3 <;> (ext ρ; simp)

/-- The draw lands in `S₀` exactly when it lands in `(S₀ ∩ A₀) \ D`, and the
events for different `y` are disjoint, so their counts add up.
Proof: `card_biUnion` (disjoint: `rtrPickO` has one value) and `filter`
extensionality: `rtrPickO … = some y` forces `y ∈ A₀ \ D` (`rtr_pickO_mem`). -/
theorem rtr_pick_sum (G : Graph) (A0 D S0 : Finset (Fin G.n)) (o : MarkOut G.n)
    (pre : List ℕ) (T : ℕ) :
    ∑ y ∈ (S0 ∩ A0) \ D, (univ.filter (fun ρ : Tape T =>
        rtrPickO G (A0 \ D) o D.card pre ρ = some y)).card =
      (univ.filter (fun ρ : Tape T =>
        ∃ y ∈ S0, rtrPickO G (A0 \ D) o D.card pre ρ = some y)).card := by
  rw [← card_biUnion]
  · congr 1
    ext ρ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff, mem_inter]
    constructor
    · rintro ⟨y, ⟨⟨hyS, -⟩, -⟩, h⟩; exact ⟨y, hyS, h⟩
    · rintro ⟨y, hyS, h⟩
      have hyA := mem_sdiff.mp (rtr_pickO_mem G _ _ _ _ ρ y h)
      exact ⟨y, ⟨⟨hyS, hyA.1⟩, hyA.2⟩, h⟩
  · intro y _ y' _ hyy'
    rw [Function.onFun, disjoint_left]
    intro ρ h1 h2
    rw [mem_filter] at h1 h2
    exact hyy' (Option.some_injective _ (h1.2.symm.trans h2.2))

/-- One step of the probability recursion, in counts: if the draw lands in
`S₀` on at least a `p` fraction of the tapes and every run from
`insert y D`, `y ∈ (S₀ ∩ A₀) \ D`, is good on at least a `p^(k - |D| - 1)`
fraction, then the run from `D` is good on at least a `p^(k - |D|)` fraction.
Proof: multiply `rtr_good_split` by `|Tape|`, rewrite each term with
`rtr_pick_indep` (`y ∉ D`), bound each good-count below by `hrec`
(`Finset.sum_le_sum`, all terms `≥ 0`), sum the draw counts with
`rtr_pick_sum`, apply `hpick`, and cancel one factor `|Tape| > 0`;
`p^(k-|D|) = p · p^(k-|D|-1)` since `k - |D| ≥ 1` (`pow_succ`). Work in `ℝ`
(`Nat.cast_le`, `Nat.cast_mul`, `Nat.cast_sum`). -/
theorem rtr_prob_step (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) (S0 : Finset (Fin G.n))
    (p : ℝ) (hp : 0 ≤ p) (T fuel : ℕ) (D : Finset (Fin G.n)) (hk : k - D.card ≠ 0)
    (hm : q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) r q).m)
    (hpick : p * (Fintype.card (Tape T) : ℝ) ≤ ((univ.filter (fun ρ : Tape T =>
        ∃ y ∈ S0, rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card : ℝ))
    (hrec : ∀ y ∈ (S0 ∩ A0) \ D, p ^ (k - (D.card + 1)) * (Fintype.card (Tape T) : ℝ) ≤
        ((univ.filter (fun ρ : Tape T => rtrGood S0
          ((trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval (withTape M ρ)))).card : ℝ)) :
    p ^ (k - D.card) * (Fintype.card (Tape T) : ℝ) ≤
      ((univ.filter (fun ρ : Tape T => rtrGood S0
        ((trialLoop G U A0 k q r e stop pre (fuel + 1) D).eval (withTape M ρ)))).card : ℝ) := by
  set N : ℝ := (Fintype.card (Tape T) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast rtr_card_tape_pos T
  set x := p ^ (k - (D.card + 1)) with hx
  have hx0 : 0 ≤ x := pow_nonneg hp _
  have hsplit := rtr_good_split M G U A0 k q r e stop pre S0 T fuel D hk hm
  have hsum := rtr_pick_sum G A0 D S0 (markOf G (U \ A0) (A0 \ D) r q) pre T
  have hexp : p ^ (k - D.card) = p * x := by
    rw [hx, ← pow_succ']; congr 1; omega
  -- G_D * N ≥ Σ_y c_y g_y ≥ x N Σ c_y = x N C ≥ x N p N
  have key : x * N * (p * N) ≤
      ((univ.filter (fun ρ : Tape T => rtrGood S0
        ((trialLoop G U A0 k q r e stop pre (fuel + 1) D).eval (withTape M ρ)))).card : ℝ) * N := by
    calc x * N * (p * N)
        ≤ x * N * ((univ.filter (fun ρ : Tape T => ∃ y ∈ S0,
            rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hpick (by positivity)
      _ = ∑ y ∈ (S0 ∩ A0) \ D, ((univ.filter (fun ρ : Tape T =>
            rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card : ℝ)
              * (x * N) := by
          rw [← hsum, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y ∈ (S0 ∩ A0) \ D, ((univ.filter (fun ρ : Tape T =>
            rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card : ℝ)
              * ((univ.filter (fun ρ : Tape T => rtrGood S0
          ((trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval (withTape M ρ)))).card : ℝ) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hrec y hy) (Nat.cast_nonneg _)
      _ = ∑ y ∈ (S0 ∩ A0) \ D, ((univ.filter (fun ρ : Tape T =>
            rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y ∧
            rtrGood S0 ((trialLoop G U A0 k q r e stop pre fuel (insert y D)).eval
              (withTape M ρ)))).card : ℝ) * N := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyD : y ∉ D := (mem_sdiff.mp hy).2
          have := rtr_pick_indep M G U A0 k q r e stop pre S0 T fuel D y hyD
          rw [hN]; exact_mod_cast this.symm
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsplit) hN0.le
  rw [hexp]
  have : p * x * N * N ≤ ((univ.filter (fun ρ : Tape T => rtrGood S0
        ((trialLoop G U A0 k q r e stop pre (fuel + 1) D).eval (withTape M ρ)))).card : ℝ) * N := by
    linarith [key]
  exact le_of_mul_le_mul_right this hN0

/-- A tape-independent good event has full count: if `P ρ` holds for every
tape, `c · |Tape| ≤ #{P}` for `c ≤ 1`.
Proof: `filter_true_of_mem`, `card_univ`; `mul_le_of_le_one_left`. -/
theorem rtr_count_all (T : ℕ) (P : Tape T → Prop) (hP : ∀ ρ, P ρ) (c : ℝ) (hc : c ≤ 1) :
    c * (Fintype.card (Tape T) : ℝ) ≤ ((univ.filter P).card : ℝ) := by
  rw [filter_true_of_mem (fun ρ _ => hP ρ), card_univ]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hc

/-- The probability recursion: from `D ⊆ A₀ ∩ S₀` with enough fuel, the run is
good on at least a `p^(k - |D|)` fraction of the tapes.
Proof: induction on `fuel` generalising `D`. `fuel = 0` contradicts the fuel
bound. For `fuel + 1`: if `k - |D| = 0`, then `|D| = k`, `stop D` by `hsol`,
the result is `.sol D` for every tape (`rtr_eval_succ`) and `rtr_count_all`
(`p^0 = 1`). If the witness bound fails, the result is `.tuple D _` with
`D ⊆ S₀` for every tape: `rtr_count_all` with `p^(k-|D|) ≤ 1`
(`pow_le_one₀`). Otherwise `rtr_prob_step` with `hstep` and, for
`y ∈ (S₀ ∩ A₀) \ D`, the IH at `insert y D` (`card_insert_of_notMem`). -/
theorem rtr_loop_prob (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) (S0 : Finset (Fin G.n))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ)
    (hstep : ∀ D : Finset (Fin G.n), D ⊆ A0 → D ⊆ S0 → D.card < k →
      q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) r q).m →
      p * (Fintype.card (Tape T) : ℝ) ≤ ((univ.filter (fun ρ : Tape T =>
        ∃ y ∈ S0, rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card : ℝ))
    (hsol : ∀ D : Finset (Fin G.n), D ⊆ A0 → D ⊆ S0 → D.card = k → stop D) :
    ∀ (fuel : ℕ) (D : Finset (Fin G.n)), k - D.card + 1 ≤ fuel → D ⊆ A0 → D ⊆ S0 →
      D.card ≤ k →
      p ^ (k - D.card) * (Fintype.card (Tape T) : ℝ) ≤
        ((univ.filter (fun ρ : Tape T => rtrGood S0
          ((trialLoop G U A0 k q r e stop pre fuel D).eval (withTape M ρ)))).card : ℝ) := by
  intro fuel
  induction fuel with
  | zero => intro D hf; omega
  | succ fuel ih =>
    intro D hf hDA hDS hDk
    by_cases h1 : k - D.card = 0
    · apply rtr_count_all
      · intro ρ
        have hs := hsol D hDA hDS (by omega)
        rw [rtr_eval_succ]
        simp [h1, hs, rtrGood]
      · rw [h1, pow_zero]
    by_cases hm : q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) r q).m
    · apply rtr_prob_step M G U A0 k q r e stop pre S0 p hp T fuel D h1 hm
      · exact hstep D hDA hDS (by omega) hm
      · intro y hy
        rw [mem_sdiff, mem_inter] at hy
        have h := ih (insert y D) (by rw [card_insert_of_notMem hy.2]; omega)
          (insert_subset hy.1.2 hDA) (insert_subset hy.1.1 hDS)
          (by rw [card_insert_of_notMem hy.2]; omega)
        rwa [card_insert_of_notMem hy.2] at h
    · apply rtr_count_all
      · intro ρ
        rw [rtr_eval_succ]
        simp [h1, hm, rtrGood, hDS]
      · exact pow_le_one₀ hp hp1

/-- The structural trial is good on at least a `p^k` fraction of the tapes.
Proof: `rtr_loop_prob` with `fuel = k + 2`, `D = ∅`, then `rtr_le_tapeProb`. -/
theorem rtr_struct_prob (M : Model DelOps ℕ) (G : Graph) (U A0 : Finset (Fin G.n))
    (k q r e : ℕ) (stop : Finset (Fin G.n) → Prop) (pre : List ℕ) (S0 : Finset (Fin G.n))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ)
    (hstep : ∀ D : Finset (Fin G.n), D ⊆ A0 → D ⊆ S0 → D.card < k →
      q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) r q).m →
      p * (Fintype.card (Tape T) : ℝ) ≤ ((univ.filter (fun ρ : Tape T =>
        ∃ y ∈ S0, rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card : ℝ))
    (hsol : ∀ D : Finset (Fin G.n), D ⊆ A0 → D ⊆ S0 → D.card = k → stop D) :
    p ^ k ≤ tapeProb T (fun ρ => rtrGood S0
      ((structTrial G U A0 k q r e stop pre).eval (withTape M ρ))) := by
  apply rtr_le_tapeProb
  have h := rtr_loop_prob M G U A0 k q r e stop pre S0 p hp hp1 T hstep hsol (k + 2) ∅
    (by simp) (empty_subset _) (empty_subset _) (by simp)
  rw [card_empty, Nat.sub_zero] at h
  convert h using 3
  ext ρ
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-! ## The probability of drawing a good vertex -/

/-- `rtrWit` reads the witness. Proof: `unfold rtrWit`; `List.getD_eq_getElem`
(length `List.length_ofFn`), `List.getElem_ofFn`. -/
theorem rtr_wit_eq {n : ℕ} (o : MarkOut n) (i : Fin o.m) : rtrWit o i.val = o.W i := by
  unfold rtrWit
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The length of the attachment list is `att`. Proof: `unfold rtrList`;
`Finset.length_toList`; `att` is `(edgesBetween W A).card` (`rfl`). -/
theorem rtr_list_length (G : Graph) (A W : Finset (Fin G.n)) :
    (rtrList G A W).length = G.toM.att A W := by
  unfold rtrList; simp [MGraph.att]

/-- `att ≤ G.m`. Proof: `unfold MGraph.att`; `card_le_univ`, `Fintype.card_fin`. -/
theorem rtr_att_le (G : Graph) (A W : Finset (Fin G.n)) : G.toM.att A W ≤ G.m := by
  unfold MGraph.att
  exact (card_le_univ _).trans (by simp)

/-- The list has at most `G.m` entries. Proof: `rtr_list_length`,
`card_le_univ`, `Fintype.card_fin`. -/
theorem rtr_list_length_le (G : Graph) (A W : Finset (Fin G.n)) :
    (rtrList G A W).length ≤ G.m := by
  rw [rtr_list_length]; exact rtr_att_le G A W

/-- The drawn witness index is `< m` (when `m ≥ 1`). Proof: `unfold rtrIdx`;
`Fin.is_lt` gives `< m - 1 + 1 = m`; `omega`. -/
theorem rtr_idx_fst_lt (G : Graph) (A : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) {T : ℕ} (ρ : Tape T) (hm : 1 ≤ o.m) : (rtrIdx G A o c pre ρ).1 < o.m := by
  unfold rtrIdx
  have := (readTape ρ (addr (pre ++ [c, 0])) (o.m - 1)).is_lt
  simp only
  omega

/-- A draw is good iff its index pair is a good pair.
Proof: `unfold rtrPickO rtrGoodPairs rtrGoodAt`; `mem_filter`, `mem_product`,
`mem_range`; the first index is `< m` (`rtr_idx_fst_lt`); for `→`, `L[j]? = some ed`
gives `j < L.length ≤ G.m` (`List.getElem?_eq_some_iff`, `rtr_list_length_le`);
`Option.map_eq_some_iff`. -/
theorem rtr_pick_good_iff (G : Graph) (A S : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) {T : ℕ} (ρ : Tape T) (hm : 1 ≤ o.m) :
    (∃ y ∈ S, rtrPickO G A o c pre ρ = some y) ↔ rtrIdx G A o c pre ρ ∈ rtrGoodPairs G A S o := by
  have hi := rtr_idx_fst_lt G A o c pre ρ hm
  unfold rtrGoodPairs rtrGoodAt
  simp only [mem_filter, mem_product, mem_range]
  unfold rtrPickO
  constructor
  · rintro ⟨y, hyS, h⟩
    rw [Option.map_eq_some_iff] at h
    obtain ⟨ed, hed, rfl⟩ := h
    refine ⟨⟨hi, ?_⟩, ed, hed, hyS⟩
    exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hed).1 (rtr_list_length_le G _ _)
  · rintro ⟨-, ed, hed, hS⟩
    exact ⟨_, hS, by rw [hed]; rfl⟩

/-- The count of one index pair `(i, j)`, `i < m`, `j < rtrLen i`: a
`1 / (m · rtrLen i)` fraction.
Proof: `rtrIdx ρ = (i, j)` iff the cell `(addr (pre++[c,0]), m-1)` has value
`i` and the cell `(addr (pre++[c,1]), rtrLen i - 1)` has value `j`
(`unfold rtrIdx rtrLen`, `Prod.ext_iff`; rewrite the second range with the
first equation); `rtr_card_two_cells` (addresses distinct by
`rtr_addr_eq_iff`), with `m - 1 + 1 = m`, `rtrLen i - 1 + 1 = rtrLen i`. -/
theorem rtr_card_idx (G : Graph) (A : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) (T i j : ℕ) (hi : i < o.m) (hj : j < rtrLen G A o i)
    (hT0 : addr (pre ++ [c, 0]) < T) (hT1 : addr (pre ++ [c, 1]) < T) (hTm : o.m ≤ T)
    (hTl : rtrLen G A o i ≤ T) :
    (univ.filter (fun ρ : Tape T => rtrIdx G A o c pre ρ = (i, j))).card *
        (o.m * rtrLen G A o i) = Fintype.card (Tape T) := by
  have hev : univ.filter (fun ρ : Tape T => rtrIdx G A o c pre ρ = (i, j)) =
      univ.filter (fun ρ : Tape T => (readTape ρ (addr (pre ++ [c, 0])) (o.m - 1)).val = i ∧
        (readTape ρ (addr (pre ++ [c, 1])) (rtrLen G A o i - 1)).val = j) := by
    refine filter_congr fun ρ _ => ?_
    simp only [rtrIdx, Prod.mk.injEq, rtrLen]
    constructor
    · rintro ⟨h1, h2⟩; subst h1; exact ⟨rfl, h2⟩
    · rintro ⟨h1, h2⟩; subst h1; exact ⟨rfl, h2⟩
  have hne : addr (pre ++ [c, 0]) ≠ addr (pre ++ [c, 1]) := by
    rw [Ne, rtr_addr_eq_iff]; omega
  have h := rtr_card_two_cells (T := T) _ (o.m - 1) i _ (rtrLen G A o i - 1) j hne hT0 (by omega)
    hT1 (by omega) (by omega) (by omega)
  rw [hev, ← h]
  congr 1
  have h1 : o.m - 1 + 1 = o.m := by omega
  have h2 : rtrLen G A o i - 1 + 1 = rtrLen G A o i := by omega
  rw [h1, h2]

/-- Good pairs have `j < rtrLen i`. Proof: `rtrGoodAt` gives `L[j]? = some _`,
so `j < L.length` (`List.getElem?_eq_some_iff`). -/
theorem rtr_goodPairs_snd_lt (G : Graph) (A S : Finset (Fin G.n)) (o : MarkOut G.n)
    (x : ℕ × ℕ) (hx : x ∈ rtrGoodPairs G A S o) : x.1 < o.m ∧ x.2 < rtrLen G A o x.1 := by
  unfold rtrGoodPairs rtrGoodAt at hx
  simp only [mem_filter, mem_product, mem_range] at hx
  obtain ⟨⟨h1, -⟩, ed, hed, -⟩ := hx
  exact ⟨h1, (List.getElem?_eq_some_iff.mp hed).1⟩

/-- The count of good draws as a sum over witnesses:
`#good = |Tape| · Σ_{i < m} g_i / (m · rtrLen i)`, `g_i` the number of good
edge indices of witness `i`.
Proof: `rtr_pick_good_iff` turns the event into `rtrIdx ρ ∈ rtrGoodPairs`;
`card_eq_sum_card_fiberwise` (`rtrIdx` maps the event into the pairs);
each fiber by `rtr_card_idx` (bounds from `rtr_goodPairs_snd_lt`, `hTm`,
`hTl`), cast to `ℝ`; regroup the sum over `rtrGoodPairs` by the first
coordinate (`Finset.sum_filter`, `Finset.sum_product`, `sum_boole`). -/
theorem rtr_pick_count_eq (G : Graph) (A S : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) (T : ℕ) (hm : 1 ≤ o.m)
    (hT0 : addr (pre ++ [c, 0]) < T) (hT1 : addr (pre ++ [c, 1]) < T) (hTm : o.m ≤ T)
    (hTl : ∀ i < o.m, rtrLen G A o i ≤ T) :
    ((univ.filter (fun ρ : Tape T => ∃ y ∈ S, rtrPickO G A o c pre ρ = some y)).card : ℝ) =
      (Fintype.card (Tape T) : ℝ) * ∑ i ∈ range o.m,
        (((range G.m).filter (fun j => rtrGoodAt G A S o i j)).card : ℝ) /
          ((o.m : ℝ) * (rtrLen G A o i : ℝ)) := by
  set P := rtrGoodPairs G A S o
  set N : ℝ := (Fintype.card (Tape T) : ℝ)
  have h1 : univ.filter (fun ρ : Tape T => ∃ y ∈ S, rtrPickO G A o c pre ρ = some y) =
      univ.filter (fun ρ : Tape T => rtrIdx G A o c pre ρ ∈ P) :=
    filter_congr fun ρ _ => rtr_pick_good_iff G A S o c pre ρ hm
  have h2 : (univ.filter (fun ρ : Tape T => rtrIdx G A o c pre ρ ∈ P)).card =
      ∑ x ∈ P, (univ.filter (fun ρ : Tape T => rtrIdx G A o c pre ρ = x)).card := by
    have := card_eq_sum_card_fiberwise (s := univ.filter (fun ρ : Tape T => rtrIdx G A o c pre ρ ∈ P))
      (t := P) (f := fun ρ : Tape T => rtrIdx G A o c pre ρ) (fun ρ hρ => (mem_filter.mp hρ).2)
    rw [this]
    refine sum_congr rfl fun x hx => ?_
    congr 1; ext ρ; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hx, h⟩
  have h3 : ∀ x ∈ P, ((univ.filter (fun ρ : Tape T => rtrIdx G A o c pre ρ = x)).card : ℝ) =
      N / ((o.m : ℝ) * (rtrLen G A o x.1 : ℝ)) := by
    rintro ⟨i, j⟩ hx
    obtain ⟨hi, hj⟩ := rtr_goodPairs_snd_lt G A S o (i, j) hx
    simp only at hi hj ⊢
    have := rtr_card_idx G A o c pre T i j hi hj hT0 hT1 hTm (hTl i hi)
    have hpos : (0 : ℝ) < (o.m : ℝ) * (rtrLen G A o i : ℝ) := by
      have : 0 < rtrLen G A o i := by omega
      positivity
    rw [eq_div_iff hpos.ne']
    simp only [N]
    exact_mod_cast this
  rw [h1, h2, Nat.cast_sum, sum_congr rfl h3, Finset.mul_sum]
  -- regroup
  simp only [P, rtrGoodPairs, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter, Nat.cast_sum, mul_div_assoc', mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Counting list positions: the positions `j < N` (`N ≥ |s|`) of
`s.toList` holding an element with property `P` are as many as the elements of
`s` with `P`. Proof: `card_bij` with `j ↦ s.toList[j]`; injective by
`List.Nodup.getElem_inj_iff`; surjective by `List.mem_iff_getElem`. -/
theorem rtr_idx_count {β : Type*} (s : Finset β) (P : β → Prop) (N : ℕ) (hN : s.card ≤ N) :
    ((range N).filter (fun j => ∃ x, s.toList[j]? = some x ∧ P x)).card = (s.filter P).card := by
  have hnd := s.nodup_toList
  refine card_bij (fun j hj => s.toList[j]'(by
      have hj2 : ∃ x, s.toList[j]? = some x ∧ P x := by simp only [mem_filter] at hj; exact hj.2
      obtain ⟨x, hx, -⟩ := hj2
      exact (List.getElem?_eq_some_iff.mp hx).1)) ?_ ?_ ?_
  · intro j hj
    have hj2 : ∃ x, s.toList[j]? = some x ∧ P x := by simp only [mem_filter] at hj; exact hj.2
    obtain ⟨x, hx, hP⟩ := hj2
    obtain ⟨hlt, hx'⟩ := List.getElem?_eq_some_iff.mp hx
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · rw [← mem_toList]; exact List.getElem_mem _
    · simp only [hx']; exact hP
  · intro j hj j' hj' h
    exact (hnd.getElem_inj_iff).mp h
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hx.1)
    refine ⟨j, ?_, rfl⟩
    simp only [mem_filter, mem_range]
    refine ⟨lt_of_lt_of_le hj (by rw [length_toList]; exact hN), _, ?_, hx.2⟩
    exact List.getElem?_eq_getElem hj

/-- The bad attachment edges (end in `A` outside `S`) of `W` (with
`W ∩ A = ∅`) are edges from `W` to `A \ S`. -/
theorem rtr_bad_sub (G : Graph) (W A S : Finset (Fin G.n)) (hWA : Disjoint W A) :
    (G.toM.edgesBetween W A).filter (fun ed => rtrEndA G A ed ∉ S) ⊆
      G.toM.edgesBetween W (A \ S) := by
  intro ed hed
  rw [mem_filter] at hed
  obtain ⟨hA, x, hx, he⟩ := rtr_endA_spec G W A hWA ed hed.1
  unfold MGraph.edgesBetween
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨x, hx, _, mem_sdiff.mpr ⟨hA, hed.2⟩, he⟩

/-- Every attachment edge of `W` (with `W ∩ A = ∅`) is good or has its end in
`A \ S`: `|E(W, A)| ≤ g + |E(W, A \ S)|`.
Proof: the indices `j < G.m` with `L[j]? = some ed` biject with `E(W, A)`
(`rtr_idx_count`); split `E(W, A)` by `rtrEndA ed ∈ S`
(`card_filter_add_card_filter_not`); the bad ones lie in `E(W, A \ S)`
(`rtr_bad_sub`). -/
theorem rtr_good_count (G : Graph) (A S W : Finset (Fin G.n)) (o : MarkOut G.n) (i : ℕ)
    (hW : rtrWit o i = W) (hWA : Disjoint W A) :
    G.toM.att A W ≤ ((range G.m).filter (fun j => rtrGoodAt G A S o i j)).card +
      (G.toM.edgesBetween W (A \ S)).card := by
  have h1 : ((range G.m).filter (fun j => rtrGoodAt G A S o i j)).card =
      ((G.toM.edgesBetween W A).filter (fun ed => rtrEndA G A ed ∈ S)).card := by
    unfold rtrGoodAt rtrList
    rw [hW]
    convert rtr_idx_count _ (fun ed => rtrEndA G A ed ∈ S) G.m (rtr_att_le G A W) using 2
    ext ed; simp
  have h2 := card_le_card (rtr_bad_sub G W A S hWA)
  have h3 := card_filter_add_card_filter_not (s := G.toM.edgesBetween W A)
    (fun ed => rtrEndA G A ed ∈ S)
  unfold MGraph.att
  omega

/-- The fraction of tapes on which round `c` draws a vertex of `S` is at least
`1 - (1/m) Σ_i b_i / a_i`, `a_i = att(W_i)`, `b_i = |E(W_i, A \ S)|`.
Proof: `rtr_pick_count_eq`; reindex `range m` by `Fin m` (`Finset.sum_range`)
and rewrite `rtrLen i = a_i` (`rtr_wit_eq`, `rtr_list_length`); for each
`i`, `g_i / (m a_i) ≥ (a_i - b_i) / (m a_i)` by `rtr_good_count` (`a_i ≥ 1`);
`Σ_i (a_i - b_i)/(m a_i) = 1 - (1/m) Σ_i b_i/a_i` (`Finset.sum_sub_distrib`,
`div_self`, `Finset.mul_sum`, `card_univ`, `Fintype.card_fin`). -/
theorem rtr_pick_prob (G : Graph) (A S : Finset (Fin G.n)) (o : MarkOut G.n) (c : ℕ)
    (pre : List ℕ) (T : ℕ) (hm : 1 ≤ o.m) (hWA : ∀ i, Disjoint (o.W i) A)
    (ha : ∀ i, 1 ≤ G.toM.att A (o.W i))
    (hT0 : addr (pre ++ [c, 0]) < T) (hT1 : addr (pre ++ [c, 1]) < T) (hTm : o.m ≤ T)
    (hTa : ∀ i, G.toM.att A (o.W i) ≤ T) :
    (1 - (1 / (o.m : ℝ)) * ∑ i, ((G.toM.edgesBetween (o.W i) (A \ S)).card : ℝ) /
        (G.toM.att A (o.W i) : ℝ)) * (Fintype.card (Tape T) : ℝ) ≤
      ((univ.filter (fun ρ : Tape T => ∃ y ∈ S, rtrPickO G A o c pre ρ = some y)).card : ℝ) := by
  have hlen : ∀ i : Fin o.m, rtrLen G A o i.val = G.toM.att A (o.W i) := fun i => by
    unfold rtrLen; rw [rtr_wit_eq, rtr_list_length]
  rw [rtr_pick_count_eq G A S o c pre T hm hT0 hT1 hTm
    (fun i hi => (hlen ⟨i, hi⟩) ▸ hTa ⟨i, hi⟩), mul_comm]
  have hN : (0 : ℝ) ≤ (Fintype.card (Tape T) : ℝ) := Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_left _ hN
  rw [Finset.sum_range (fun i => (((range G.m).filter (fun j => rtrGoodAt G A S o i j)).card : ℝ) /
          ((o.m : ℝ) * (rtrLen G A o i : ℝ)))]
  have hm0 : (0 : ℝ) < (o.m : ℝ) := by exact_mod_cast hm
  have hrw : (1 : ℝ) - (1 / (o.m : ℝ)) * ∑ i, ((G.toM.edgesBetween (o.W i) (A \ S)).card : ℝ) /
        (G.toM.att A (o.W i) : ℝ) = ∑ i : Fin o.m, ((G.toM.att A (o.W i) : ℝ) -
          ((G.toM.edgesBetween (o.W i) (A \ S)).card : ℝ)) / ((o.m : ℝ) * (G.toM.att A (o.W i) : ℝ)) := by
    rw [Finset.mul_sum]
    have : ∀ i : Fin o.m, ((G.toM.att A (o.W i) : ℝ) -
          ((G.toM.edgesBetween (o.W i) (A \ S)).card : ℝ)) / ((o.m : ℝ) * (G.toM.att A (o.W i) : ℝ)) =
        1 / (o.m : ℝ) - 1 / (o.m : ℝ) * (((G.toM.edgesBetween (o.W i) (A \ S)).card : ℝ) /
          (G.toM.att A (o.W i) : ℝ)) := fun i => by
      have ha0 : (0 : ℝ) < (G.toM.att A (o.W i) : ℝ) := by exact_mod_cast ha i
      field_simp
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib]
    simp [hm0.ne']
  rw [hrw]
  apply Finset.sum_le_sum
  intro i _
  rw [hlen i]
  have ha0 : (0 : ℝ) < (G.toM.att A (o.W i) : ℝ) := by exact_mod_cast ha i
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := rtr_good_count G A S (o.W i) o i.val (rtr_wit_eq o i) (hWA i)
  have h' : ((G.toM.att A (o.W i) : ℕ) : ℝ) ≤ (((range G.m).filter (fun j => rtrGoodAt G A S o i j)).card : ℝ) +
      ((G.toM.edgesBetween (o.W i) (A \ S)).card : ℝ) := by exact_mod_cast this
  linarith

/-! ## `markOf` -/

/-- Edges of the subgraph: `rtrSub G Y` has the edges of `G` inside `Y`.
For `X ⊆ Y`, its connectivity graph on `X` is that of `G`.
Proof: `ext u v`; `unfold MGraph.adjGraph rtrSub`; `→`: take `e.1`; `←`: the
edge `e` with ends `s(u, v)`, `u, v ∈ X ⊆ Y` is in `edgesIn Y`
(`unfold MGraph.edgesIn; simp`, `Sym2.mem_iff`). -/
theorem rtr_sub_adjGraph (G : Graph) {X Y : Finset (Fin G.n)} (hXY : X ⊆ Y) :
    (rtrSub G Y).adjGraph X = G.toM.adjGraph X := by
  ext u v
  simp only [MGraph.adjGraph, rtrSub]
  constructor
  · rintro ⟨hu, hv, huv, e, he⟩; exact ⟨hu, hv, huv, e.1, he⟩
  · rintro ⟨hu, hv, huv, e, he⟩
    refine ⟨hu, hv, huv, ⟨e, ?_⟩, he⟩
    unfold MGraph.edgesIn
    simp only [mem_filter, mem_univ, true_and]
    intro w hw
    change w ∈ G.toM.ends e at hw
    rw [he, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hXY hu
    · exact hXY hv

/-- Components of `X ⊆ Y` are the same in `rtrSub G Y` and `G`.
Proof: `unfold MGraph.compVerts`; `rw [rtr_sub_adjGraph G hXY]`. -/
theorem rtr_sub_compVerts (G : Graph) {X Y : Finset (Fin G.n)} (hXY : X ⊆ Y) (v : Fin G.n) :
    (rtrSub G Y).compVerts X v = G.toM.compVerts X v := by
  unfold MGraph.compVerts; rw [rtr_sub_adjGraph G hXY]

-- proof of `rtr_sub_edgesBetween_card` by claude-haiku (fallback, compile round 1)
/-- Edges between `X` and `Z` inside `Y` correspond to those of `G`.
Proof: `card_bij` / `card_nbij'` with `Subtype.val` from the left and
`fun e => ⟨e, _⟩` back; an edge with ends `s(x, z)`, `x ∈ X`, `z ∈ Z`, both in
`Y`, is in `edgesIn Y` (`unfold MGraph.edgesIn MGraph.edgesBetween; simp`). -/
theorem rtr_sub_edgesBetween_card (G : Graph) {X Z Y : Finset (Fin G.n)} (hXY : X ⊆ Y)
    (hZY : Z ⊆ Y) :
    ((rtrSub G Y).edgesBetween X Z).card = (G.toM.edgesBetween X Z).card := by
  unfold MGraph.edgesBetween
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    obtain ⟨x, hx, z, hz, h⟩ := he
    have hmem : e ∈ G.toM.edgesIn Y := by
      unfold MGraph.edgesIn
      simp only [mem_filter, mem_univ, true_and]
      intro v hv
      rw [h, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hXY hx
      · exact hZY hz
    refine ⟨⟨e, hmem⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨x, hx, z, hz, h⟩

theorem rtr_sub_compEdges_card_mem (G : Graph) {X Y : Finset (Fin G.n)} (hXY : X ⊆ Y)
    (v : Fin G.n) (e : {e : Fin G.m // e ∈ G.toM.edgesIn Y}) :
    e ∈ (rtrSub G Y).compEdges X v ↔ e.1 ∈ G.toM.compEdges X v := by
  have hc := rtr_sub_compVerts G hXY v
  unfold MGraph.compEdges MGraph.edgesIn at *
  simp only [mem_filter, mem_univ, true_and]
  rw [hc]
  exact Iff.rfl

-- proof of `rtr_sub_compEdges_card` by claude-opus (fallback, compile round 1)
/-- The component edges of `X ⊆ Y` correspond.
Proof: as `rtr_sub_edgesBetween_card`, with `rtr_sub_compVerts`; an edge of
`G[X]` has both ends in `X ⊆ Y`. -/
theorem rtr_sub_compEdges_card (G : Graph) {X Y : Finset (Fin G.n)} (hXY : X ⊆ Y) (v : Fin G.n) :
    ((rtrSub G Y).compEdges X v).card = (G.toM.compEdges X v).card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    exact (rtr_sub_compEdges_card_mem G hXY v e).mp he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    have hX : ∀ w ∈ G.toM.ends e, w ∈ X := by
      unfold MGraph.compEdges MGraph.edgesIn at he
      simp only [mem_filter, mem_univ, true_and] at he
      exact he.1
    have hmem : e ∈ G.toM.edgesIn Y := by
      unfold MGraph.edgesIn
      simp only [mem_filter, mem_univ, true_and]
      intro w hw
      exact hXY (hX w hw)
    exact ⟨⟨e, hmem⟩, (rtr_sub_compEdges_card_mem G hXY v ⟨e, hmem⟩).mpr he, rfl⟩

/-- `Π_r` membership of `X ⊆ Y` is the same in `rtrSub G Y` and `G`.
Proof: `unfold MGraph.InPi`; rewrite with `rtr_sub_compEdges_card` and
`rtr_sub_compVerts`. -/
theorem rtr_sub_inPi (G : Graph) {X Y : Finset (Fin G.n)} (hXY : X ⊆ Y) (r : ℕ) :
    (rtrSub G Y).InPi r X ↔ G.toM.InPi r X := by
  unfold MGraph.InPi
  simp only [rtr_sub_compEdges_card G hXY, rtr_sub_compVerts G hXY]

/-- Membership in a filter with an arbitrary decidability instance. -/
theorem rtr_sub_att_mem {α : Type*} (p : α → Prop) (h : DecidablePred p)
    (s : Finset α) (a : α) : a ∈ @Finset.filter α p h s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

-- proof of `rtr_sub_att` by claude-haiku (fallback, compile round 1)
/-- With `Y = X ∪ A`, `X ∩ A = ∅` and `W ⊆ X`: attachments to the complement of
`X` in `rtrSub G Y` are the attachments to `A` in `G`.
Proof: `unfold MGraph.att`; `card_nbij'` with `Subtype.val`: an edge of
`G[X ∪ A]` with ends `s(w, z)`, `w ∈ W`, `z ∉ X`, has `z ∈ A`; conversely
`z ∈ A` gives `z ∉ X` (`disjoint_left`), and the edge lies in `edgesIn (X ∪ A)`. -/
theorem rtr_sub_att (G : Graph) {X A W : Finset (Fin G.n)} (hXA : Disjoint X A) (hWX : W ⊆ X) :
    (rtrSub G (X ∪ A)).att (univ \ X) W = G.toM.att A W := by
  unfold MGraph.att MGraph.edgesBetween
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    obtain ⟨_, h2⟩ := (rtr_sub_att_mem _ _ _ _).mp he
    obtain ⟨x, hx, z, hz, hez⟩ := h2
    have hE := e.2
    unfold MGraph.edgesIn at hE
    obtain ⟨_, hE2⟩ := (rtr_sub_att_mem _ _ _ _).mp hE
    have hm : z ∈ G.toM.ends e.1 := by
      rw [show G.toM.ends e.1 = s(x, z) from hez]
      simp
    have hzU : z ∈ X ∪ A := hE2 z hm
    have hzA : z ∈ A := by
      rcases Finset.mem_union.mp hzU with h | h
      · exact absurd h (Finset.mem_sdiff.mp hz).2
      · exact h
    exact (rtr_sub_att_mem _ _ _ _).mpr ⟨mem_univ _, x, hx, z, hzA, hez⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨_, x, hx, a, ha, hea⟩ := (rtr_sub_att_mem _ _ _ _).mp he
    have hE : e ∈ G.toM.edgesIn (X ∪ A) := by
      unfold MGraph.edgesIn
      refine (rtr_sub_att_mem _ _ _ _).mpr ⟨mem_univ _, fun v hv => ?_⟩
      rw [hea, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_union_left _ (hWX hx)
      · exact Finset.mem_union_right _ ha
    refine ⟨⟨e, hE⟩, ?_, rfl⟩
    have haU : a ∈ univ \ X :=
      Finset.mem_sdiff.mpr ⟨mem_univ _, fun haX => (Finset.disjoint_left.mp hXA haX) ha⟩
    exact (rtr_sub_att_mem _ _ _ _).mpr ⟨mem_univ _, x, hx, a, haU, hea⟩

/-- `lem:marking` for `G[X ∪ A]` and attachments to `A`: some output meets
`MarkValid` when `G[X] ∈ Π_r` and `X ∩ A = ∅`.
Proof: apply `MGraph.Proved.marking` to `rtrSub G (X ∪ A)` with the set
`univ \ X` (so `univ \ (univ \ X) = X`, `rtr_sub_inPi`), get `m, W, Z`, and
take `⟨m, W, Z⟩`; translate each clause: `W i ⊆ X`; reachability
(`rtr_sub_adjGraph`, `W i ⊆ X ∪ A`); `att` (`rtr_sub_att`); components of
`X \ Z` (`rtr_sub_compVerts`, `rtr_sub_att`, `rtr_sub_edgesBetween_card`). -/
theorem rtr_marking_exists (G : Graph) (X A : Finset (Fin G.n)) (r q : ℕ)
    (hX : G.toM.InPi r X) (hXA : Disjoint X A) : ∃ o : MarkOut G.n, MarkValid G X A r q o := by
  have hXY : X ⊆ X ∪ A := subset_union_left
  have hc : univ \ (univ \ X) = X := by ext v; simp
  have hF : (rtrSub G (X ∪ A)).InPi r (univ \ (univ \ X)) := by
    rw [hc, rtr_sub_inPi G hXY]; exact hX
  obtain ⟨m, W, Z, hW, hdisj, hZ, hWi, hZm, hcomp⟩ :=
    MGraph.Proved.marking (rtrSub G (X ∪ A)) r q (univ \ X) hF
  rw [hc] at hW hZ hcomp
  refine ⟨⟨m, W, Z⟩, hW, hdisj, hZ, fun i => ?_, hZm, fun w hw => ?_⟩
  · obtain ⟨hne, hreach, hatt⟩ := hWi i
    refine ⟨hne, fun u hu v hv => ?_, ?_⟩
    · have := hreach u hu v hv
      rwa [rtr_sub_adjGraph G ((hW i).trans hXY)] at this
    · rwa [rtr_sub_att G hXA (hW i)] at hatt
  · obtain ⟨h1, h2⟩ := hcomp w hw
    have hsub : X \ Z ⊆ X ∪ A := sdiff_subset.trans hXY
    rw [rtr_sub_compVerts G hsub] at h1 h2
    have hcX : G.toM.compVerts (X \ Z) w ⊆ X := by
      intro v hv
      unfold MGraph.compVerts at hv
      exact (mem_sdiff.mp (mem_filter.mp hv).1).1
    refine ⟨?_, ?_⟩
    · rwa [rtr_sub_att G hXA hcX] at h1
    · rwa [rtr_sub_edgesBetween_card G (hcX.trans hXY) (hZ.trans hXY)] at h2

/-- `markOf` meets its specification. Proof: `Classical.epsilon_spec`
applied to `rtr_marking_exists` (`unfold markOf`). -/
theorem rtr_markOf_valid (G : Graph) (X A : Finset (Fin G.n)) (r q : ℕ)
    (hX : G.toM.InPi r X) (hXA : Disjoint X A) : MarkValid G X A r q (markOf G X A r q) := by
  unfold markOf
  exact Classical.epsilon_spec (rtr_marking_exists G X A r q hX hXA)

/-- A valid marking has at most `n` witnesses (pairwise disjoint, non-empty).
Proof: the sets `W i` are disjoint and non-empty, so
`m = Σ_i 1 ≤ Σ_i |W i| = |⋃ W i| ≤ n` (`card_biUnion`, `card_le_univ`). -/
theorem rtr_markValid_m_le (G : Graph) (X A : Finset (Fin G.n)) (r q : ℕ) (o : MarkOut G.n)
    (ho : MarkValid G X A r q o) : o.m ≤ G.n := by
  obtain ⟨-, hdisj, -, hW, -⟩ := ho
  have h1 : (univ.biUnion o.W).card = ∑ i, (o.W i).card :=
    card_biUnion (fun i _ j _ hij => hdisj i j hij)
  have h2 : (univ.biUnion o.W).card ≤ G.n := (card_le_univ _).trans (by simp)
  have h3 : ∑ _i : Fin o.m, 1 ≤ ∑ i, (o.W i).card :=
    sum_le_sum fun i _ => (hW i).1.card_pos
  simp at h3
  omega

/-! ## Tape length -/

/-- Addresses of round `j ≤ k` are below `rtrT0`, for `b ≤ 1`.
Proof: `unfold rtrT0`; the term `j` of the sum (`single_le_sum`, `j ∈ range (k+1)`)
is at least `addr (pre ++ [j, b])` (`b = 0` or `b = 1`, `interval_cases b`); `omega`. -/
theorem rtr_T0_addr (G : Graph) (pre : List ℕ) (k j b : ℕ) (hj : j ≤ k) (hb : b ≤ 1) :
    addr (pre ++ [j, b]) < rtrT0 G pre k := by
  unfold rtrT0
  have h : addr (pre ++ [j, 0]) + addr (pre ++ [j, 1]) ≤
      ∑ j ∈ range (k + 1), (addr (pre ++ [j, 0]) + addr (pre ++ [j, 1])) :=
    single_le_sum (f := fun j => addr (pre ++ [j, 0]) + addr (pre ++ [j, 1]))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  interval_cases b <;> omega

/-- `G.n < rtrT0` and `G.m < rtrT0`. Proof: `unfold rtrT0; omega`. -/
theorem rtr_T0_nm (G : Graph) (pre : List ℕ) (k : ℕ) : G.n < rtrT0 G pre k ∧ G.m < rtrT0 G pre k := by
  unfold rtrT0; omega

/-- The draw probability for the marking chosen by `trialLoop` at `D`: if
`G[U \ A₀] ∈ Π_r`, `q ≥ 1`, `D ⊆ A₀`, `|D| ≤ k`, the witness bound is exceeded
and `T ≥ rtrT0 G pre k`, then a draw lands in `S` on at least a
`1 - (1/m) Σ_i b_i / a_i` fraction of the tapes.
Proof: `rtr_pick_prob` with `o = markOf …` (valid by `rtr_markOf_valid`;
`U \ A₀` and `A₀ \ D` are disjoint): `m ≥ 1` from `hm`; `W i ⊆ U \ A₀` is
disjoint from `A₀ \ D`; `a_i ≥ q ≥ 1`; tape bounds by `rtr_T0_addr`
(`|D| ≤ k`), `rtr_markValid_m_le`, `rtr_att_le` and `rtr_T0_nm`. -/
theorem rtr_pick_prob_markOf (G : Graph) (U A0 D S : Finset (Fin G.n)) (k q r e : ℕ)
    (pre : List ℕ) (T : ℕ) (hF : G.toM.InPi r (U \ A0)) (hq : 1 ≤ q) (hDk : D.card ≤ k)
    (hm : q * (k + (A0 \ D).card + e) < (markOf G (U \ A0) (A0 \ D) r q).m)
    (hT : rtrT0 G pre k ≤ T) :
    (1 - (1 / ((markOf G (U \ A0) (A0 \ D) r q).m : ℝ)) *
        ∑ i, ((G.toM.edgesBetween ((markOf G (U \ A0) (A0 \ D) r q).W i) ((A0 \ D) \ S)).card : ℝ) /
          (G.toM.att (A0 \ D) ((markOf G (U \ A0) (A0 \ D) r q).W i) : ℝ)) *
        (Fintype.card (Tape T) : ℝ) ≤
      ((univ.filter (fun ρ : Tape T =>
        ∃ y ∈ S, rtrPickO G (A0 \ D) (markOf G (U \ A0) (A0 \ D) r q) D.card pre ρ = some y)).card : ℝ) := by
  have hdis : Disjoint (U \ A0) (A0 \ D) :=
    disjoint_left.mpr fun v hv hv' => (mem_sdiff.mp hv).2 (mem_sdiff.mp hv').1
  have hv := rtr_markOf_valid G (U \ A0) (A0 \ D) r q hF hdis
  have hmn := rtr_markValid_m_le G _ _ r q _ hv
  obtain ⟨hW, -, -, hWi, -, -⟩ := hv
  have hnm := rtr_T0_nm G pre k
  apply rtr_pick_prob
  · omega
  · exact fun i => disjoint_of_subset_left (hW i) hdis
  · exact fun i => le_trans hq (hWi i).2.2
  · exact lt_of_lt_of_le (rtr_T0_addr G pre k _ 0 hDk (by norm_num)) hT
  · exact lt_of_lt_of_le (rtr_T0_addr G pre k _ 1 hDk le_rfl) hT
  · omega
  · intro i; have := rtr_att_le G (A0 \ D) ((markOf G (U \ A0) (A0 \ D) r q).W i); omega

end SubexpDeletion
