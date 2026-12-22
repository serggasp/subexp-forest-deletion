module

public import SubexpDeletion.Proofs.RandomizedHelpers

@[expose] public section

/-!
# `itercomp_random` (`lem:itercomp`, randomized form)

Proof of `SubexpDeletion.itercomp_random`, restated as
`SubexpDeletion.Proved.itercomp_random`.

Plan.
* Unfolding: `iterUpTo … (i+1)` evaluates/costs as round `i` on top of
  `iterUpTo … i` (`rnd_eval_succ_*`, `rnd_time_succ_*`).
* Soundness: after `i` rounds the output is `none` or a solution on
  `Uᵢ = {v < i}` (`rnd_sound_iter`), by `hempty`, `hhered`, `hsound`.
* Time: at most `i · (cost(step G) + f G k)` after `i` rounds
  (`rnd_time_iter`); `comp` is only called on a `CompPre` input.
* Probability: the output of the first `i` rounds depends only on the columns
  `addr (j :: _)`, `j < i` (`rnd_iter_local`), round `i`'s call only on the
  columns `addr (i :: _)` (`hlocal`); these column sets are disjoint
  (`rnd_addr_head_inj`), so they are independent (`rnd_indep`). Each round
  adds at most `ε = 1/(3n)` failure probability (`rnd_round_bound`); after
  `n` rounds the failure probability is at most `n · ε ≤ 1/3`. A uniform `T₀`
  for the finitely many (round, `S`) pairs comes from `rnd_uniform_T0`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

universe v

section IterComp

variable {Q : Type → Type v}

/-! ## Unfolding `iterUpTo` -/

/-- Zero rounds return `some ∅`. -/
theorem rnd_eval_zero (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k T : ℕ) (ρ : Tape T) :
    (iterUpTo stepQ comp G k 0).eval (withTape M ρ) = some ∅ := rfl

/-- Zero rounds cost nothing.
Proof idea: `simp [iterUpTo]` (`Prog.time_pure`). -/
theorem rnd_time_zero (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k T : ℕ) (ρ : Tape T) :
    (iterUpTo stepQ comp G k 0).time (withTape M ρ) = 0 := by
  simp [iterUpTo]

/-- Once `none`, always `none`. -/
theorem rnd_eval_succ_none (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k i T : ℕ) (ρ : Tape T)
    (h : (iterUpTo stepQ comp G k i).eval (withTape M ρ) = none) :
    (iterUpTo stepQ comp G k (i + 1)).eval (withTape M ρ) = none := by
  simp [iterUpTo, h]

/-- A small `A₀ = S ∪ {i}` is returned directly. -/
theorem rnd_eval_succ_le (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k i T : ℕ) (ρ : Tape T) (S : Finset (Fin G.n))
    (h : (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S)
    (hc : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k) :
    (iterUpTo stepQ comp G k (i + 1)).eval (withTape M ρ) =
      some (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) := by
  simp [iterUpTo, h, hc]

/-- A large `A₀ = S ∪ {i}` is passed to the compression step with stream `i`. -/
theorem rnd_eval_succ_gt (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k i T : ℕ) (ρ : Tape T) (S : Finset (Fin G.n))
    (h : (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S)
    (hc : ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k) :
    (iterUpTo stepQ comp G k (i + 1)).eval (withTape M ρ) =
      (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
        (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) := by
  simp [iterUpTo, h, hc]

/-- Cost of a round ending in `none` already before it. -/
theorem rnd_time_succ_none (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k i T : ℕ) (ρ : Tape T)
    (h : (iterUpTo stepQ comp G k i).eval (withTape M ρ) = none) :
    (iterUpTo stepQ comp G k (i + 1)).time (withTape M ρ) =
      M.cost (stepQ G) + (iterUpTo stepQ comp G k i).time (withTape M ρ) := by
  simp [iterUpTo, h]; rfl

/-- Cost of a round with small `A₀`. -/
theorem rnd_time_succ_le (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k i T : ℕ) (ρ : Tape T) (S : Finset (Fin G.n))
    (h : (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S)
    (hc : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k) :
    (iterUpTo stepQ comp G k (i + 1)).time (withTape M ρ) =
      M.cost (stepQ G) + (iterUpTo stepQ comp G k i).time (withTape M ρ) := by
  simp [iterUpTo, h, hc]; rfl

/-- Cost of a round calling the compression step. -/
theorem rnd_time_succ_gt (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k i T : ℕ) (ρ : Tape T) (S : Finset (Fin G.n))
    (h : (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S)
    (hc : ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k) :
    (iterUpTo stepQ comp G k (i + 1)).time (withTape M ρ) =
      M.cost (stepQ G) + (iterUpTo stepQ comp G k i).time (withTape M ρ) +
        (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
          (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).time (withTape M ρ) := by
  simp [iterUpTo, h, hc, add_assoc]; rfl

/-! ## Solutions along the rounds -/

-- proof of `rnd_isSolOn_zero` by claude-haiku (fallback, compile round 1)
/-- The empty set solves `G[{v < 0}] = G[∅]`.
Proof idea: rewrite with `rnd_filter_lt_zero`; `IsSolOn` unfolds to
`∅ ⊆ ∅ ∧ 0 ≤ k ∧ Pi G (∅ \ ∅)`; the last by `sdiff_self`/`Finset.empty_sdiff`
and `hempty G`. -/
theorem rnd_isSolOn_zero (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hempty : ∀ G : Graph, Pi G ∅) (G : Graph) (k : ℕ) :
    IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < 0)) ∅ k := by
  have h : (univ.filter (fun v : Fin G.n => v.val < 0)) = ∅ := by
    ext v; simp
  rw [h]
  refine ⟨subset_refl _, Nat.zero_le _, ?_⟩
  rw [sdiff_self]
  exact hempty G

-- proof of `rnd_pi_succ` by claude-haiku (fallback, compile round 1)
/-- `G[U_{i+1} \ (S ∪ {i})] ∈ Π` when `S` solves `G[U_i]`.
Proof idea: `hhered` with `rnd_sdiff_succ_subset G.n i S` and `hS.2.2`. -/
theorem rnd_pi_succ (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (G : Graph) (k i : ℕ) (S : Finset (Fin G.n))
    (hS : IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k) :
    Pi G (univ.filter (fun v : Fin G.n => v.val < i + 1) \
      (S ∪ univ.filter (fun v : Fin G.n => v.val = i))) := by
  refine hhered G _ _ ?_ hS.2.2
  intro v hv
  simp only [mem_sdiff, mem_union, mem_filter, mem_univ, true_and] at hv ⊢
  rcases hv with ⟨h1, h2⟩
  have hne : v.val ≠ i := fun h => h2 (Or.inr h)
  exact ⟨by omega, fun hS' => h2 (Or.inl hS')⟩

-- proof of `rnd_isSolOn_succ` by claude-haiku (fallback, compile round 2)
/-- A small `A₀ = S ∪ {i}` solves `G[U_{i+1}]`.
Proof idea: `⟨rnd_union_subset_succ G.n i S hS.1, hc, rnd_pi_succ … hS⟩`. -/
theorem rnd_isSolOn_succ (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (G : Graph) (k i : ℕ) (S : Finset (Fin G.n))
    (hS : IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k)
    (hc : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k) :
    IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i + 1))
      (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k := by
  refine ⟨?_, hc, rnd_pi_succ Pi hhered G k i S hS⟩
  intro v hv
  have hS1 := hS.1
  simp only [mem_union, mem_filter, mem_univ, true_and] at hv ⊢
  rcases hv with h | h
  · have h' := hS1 h
    simp only [mem_filter, mem_univ, true_and] at h'
    omega
  · omega

-- proof of `rnd_compPre_succ` by claude-haiku (fallback, compile round 1)
/-- A large `A₀ = S ∪ {i}` is a valid input of the compression step.
Proof idea: `A₀ ⊆ U_{i+1}` by `rnd_union_subset_succ`; `|A₀| = k + 1` from
`rnd_card_union_le G.n i k S hS.2.1` and `¬ |A₀| ≤ k` (`omega`);
`Π` by `rnd_pi_succ`. -/
theorem rnd_compPre_succ (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (G : Graph) (k i : ℕ) (S : Finset (Fin G.n))
    (hS : IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k)
    (hc : ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k) :
    CompPre Pi G (univ.filter (fun v : Fin G.n => v.val < i + 1))
      (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k := by
  have hsub1 : (univ.filter (fun v : Fin G.n => v.val = i)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (by omega))
  have hcardU : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ S.card + 1 :=
    (Finset.card_union_le _ _).trans (by omega)
  have hS1 := hS.1
  have hS2 := hS.2.1
  refine ⟨?_, ?_, rnd_pi_succ Pi hhered G k i S hS⟩
  · intro v hv
    simp only [mem_union, mem_filter, mem_univ, true_and] at hv ⊢
    rcases hv with h | h
    · have h' := hS1 h
      simp only [mem_filter, mem_univ, true_and] at h'
      omega
    · omega
  · omega

-- proof of `rnd_sound_iter` by claude-haiku (fallback, compile round 1)
/-- Soundness invariant: after `i` rounds, an output `some S` solves `G[{v < i}]`,
for every tape.
Proof idea: induction on `i` (generalizing `S`). For `0`: `rnd_eval_zero`
gives `S = ∅`, then `rnd_isSolOn_zero`. For `i + 1`: case on
`(iterUpTo … i).eval (withTape M ρ)`:
* `none`: `rnd_eval_succ_none` contradicts `h`;
* `some S'` (solution on `U_i` by IH): if `|S' ∪ {i}| ≤ k`, `rnd_eval_succ_le`
  gives `S = S' ∪ {i}` and `rnd_isSolOn_succ`; otherwise `rnd_eval_succ_gt` and
  `hsound T ρ G _ _ k i (rnd_compPre_succ …)`, rewriting the `match` with `h`. -/
theorem rnd_sound_iter (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (G : Graph) (k T : ℕ) (ρ : Tape T) (i : ℕ) (S : Finset (Fin G.n))
    (h : (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S) :
    IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k := by
  induction i generalizing S with
  | zero =>
    have hS : S = ∅ := (Option.some.inj ((rnd_eval_zero M stepQ comp G k T ρ).symm.trans h)).symm
    subst hS
    exact rnd_isSolOn_zero Pi hempty G k
  | succ i ih =>
    cases hi : (iterUpTo stepQ comp G k i).eval (withTape M ρ) with
    | none =>
      rw [rnd_eval_succ_none M stepQ comp G k i T ρ hi] at h
      simp at h
    | some S' =>
      have hS' := ih S' hi
      by_cases hc : (S' ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k
      · rw [rnd_eval_succ_le M stepQ comp G k i T ρ S' hi hc] at h
        have hSeq : S = S' ∪ univ.filter (fun v : Fin G.n => v.val = i) :=
          (Option.some.inj h).symm
        subst hSeq
        exact rnd_isSolOn_succ Pi hhered G k i S' hS' hc
      · rw [rnd_eval_succ_gt M stepQ comp G k i T ρ S' hi hc] at h
        have hall := hsound T ρ G (univ.filter (fun v : Fin G.n => v.val < i + 1))
          (S' ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i
          (rnd_compPre_succ Pi hhered G k i S' hS' hc)
        rw [h] at hall
        exact hall

-- proof of `rnd_sound_final` by claude-haiku (fallback, compile round 1)
/-- Soundness of `iterComp` (first conjunct of the target).
Proof idea: `unfold iterComp`; `cases h : (iterUpTo … G.n).eval _`; `none`
is trivial; for `some S` use `rnd_sound_iter` and rewrite
`rnd_filter_lt_self G.n`. -/
theorem rnd_sound_final (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (G : Graph) (k T : ℕ) (ρ : Tape T) :
    match (iterComp stepQ comp G k).eval (withTape M ρ) with
    | none => True
    | some S => IsSolOn Pi G univ S k := by
  unfold iterComp
  cases hS : (iterUpTo stepQ comp G k G.n).eval (withTape M ρ) with
  | none => trivial
  | some S =>
    have h := rnd_sound_iter M stepQ comp Pi hempty hhered hsound G k T ρ G.n S hS
    have hu : univ.filter (fun v : Fin G.n => v.val < G.n) = univ := by
      ext v
      simp [v.isLt]
    rw [hu] at h
    exact h

/-! ## Time -/

-- proof of `rnd_time_iter` by claude-haiku (fallback, compile round 1)
/-- Time after `i` rounds.
Proof idea: induction on `i`; `0`: `rnd_time_zero`, `simp`. For `i + 1`, push
casts (`(↑(i+1) : ℝ) * c = i * c + c`) and case on the evaluation after `i` rounds:
`none` (`rnd_time_succ_none`), `some S` with small `A₀` (`rnd_time_succ_le`):
cost is `cost(step) + time_i ≤ cost(step) + i·c`, and `0 ≤ f G k` (`hfnn`);
large `A₀` (`rnd_time_succ_gt`): the extra term is `≤ f G k` by `htime` with
`rnd_compPre_succ` and `rnd_sound_iter`. Finish with `push_cast` and `linarith`. -/
theorem rnd_time_iter (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop) (f : Graph → ℕ → ℝ)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (htime : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k → (((comp G U A0 k r).time (withTape M ρ) : ℕ) : ℝ) ≤ f G k)
    (hfnn : ∀ G k, 0 ≤ f G k)
    (G : Graph) (k T : ℕ) (ρ : Tape T) (i : ℕ) :
    (((iterUpTo stepQ comp G k i).time (withTape M ρ) : ℕ) : ℝ) ≤
      i * ((M.cost (stepQ G) : ℝ) + f G k) := by
  induction i with
  | zero =>
    rw [rnd_time_zero M stepQ comp G k T ρ]
    simp
  | succ i ih =>
    have hf := hfnn G k
    cases hi : (iterUpTo stepQ comp G k i).eval (withTape M ρ) with
    | none =>
      rw [rnd_time_succ_none M stepQ comp G k i T ρ hi]
      push_cast
      nlinarith [ih, hf]
    | some S =>
      by_cases hc : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k
      · rw [rnd_time_succ_le M stepQ comp G k i T ρ S hi hc]
        push_cast
        nlinarith [ih, hf]
      · rw [rnd_time_succ_gt M stepQ comp G k i T ρ S hi hc]
        have hS := rnd_sound_iter M stepQ comp Pi hempty hhered hsound G k T ρ i S hi
        have hpre := rnd_compPre_succ Pi hhered G k i S hS hc
        have ht := htime T ρ G _ _ k i hpre
        push_cast
        nlinarith [ih, hf, ht]

/-! ## Locality -/

-- proof of `rnd_iter_local` by claude-haiku (fallback, compile round 2)
/-- The first `i` rounds read only the cells at addresses `addr (j :: _)`, `j < i`.
Proof idea: induction on `i`. `0`: both sides are `some ∅` (`rnd_eval_zero`).
`i + 1`: by IH (restricting `h` to `j < i`) the evaluations after `i` rounds
agree; rewrite one into the other and case on the common value: `none`
(`rnd_eval_succ_none` on both sides), small `A₀` (`rnd_eval_succ_le`), large `A₀`
(`rnd_eval_succ_gt` on both sides and `hlocal … i T ρ ρ'` with
`h i (Nat.lt_succ_self i)`). -/
theorem rnd_iter_local (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (k T : ℕ) (ρ ρ' : Tape T) (i : ℕ)
    (h : ∀ j < i, ∀ (l : List ℕ) (n : ℕ),
      readTape ρ (addr (j :: l)) n = readTape ρ' (addr (j :: l)) n) :
    (iterUpTo stepQ comp G k i).eval (withTape M ρ) =
      (iterUpTo stepQ comp G k i).eval (withTape M ρ') := by
  induction i with
  | zero =>
    rw [rnd_eval_zero M stepQ comp G k T ρ, rnd_eval_zero M stepQ comp G k T ρ']
  | succ i ih =>
    have hprev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hi := h i (Nat.lt_succ_self i)
    have hB : (iterUpTo stepQ comp G k i).eval (withTape M ρ') =
        (iterUpTo stepQ comp G k i).eval (withTape M ρ) := hprev.symm
    cases hA : (iterUpTo stepQ comp G k i).eval (withTape M ρ) with
    | none =>
      rw [rnd_eval_succ_none M stepQ comp G k i T ρ hA,
        rnd_eval_succ_none M stepQ comp G k i T ρ' (hB.trans hA)]
    | some S =>
      by_cases hc : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k
      · rw [rnd_eval_succ_le M stepQ comp G k i T ρ S hA hc,
          rnd_eval_succ_le M stepQ comp G k i T ρ' S (hB.trans hA) hc]
      · rw [rnd_eval_succ_gt M stepQ comp G k i T ρ S hA hc,
          rnd_eval_succ_gt M stepQ comp G k i T ρ' S (hB.trans hA) hc]
        exact hlocal G _ _ k i T ρ ρ' hi

-- proof of `rnd_iter_local_cols` by claude-haiku (fallback, compile round 1)
/-- The first `i` rounds do not read the columns `addr (i :: _)`.
Proof idea: apply `rnd_iter_local`; for `j < i`, `l`, `n` use
`rnd_readTape_congr` with `hcol ⟨addr (j :: l), hp⟩`; the side condition
`¬ ∃ l', addr (j :: l) = addr (i :: l')` holds since `rnd_addr_head_inj` would
give `j = i`, contradicting `j < i`. -/
theorem rnd_iter_local_cols (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (k T : ℕ) (ρ ρ' : Tape T) (i : ℕ)
    (hcol : ∀ p : Fin T, ¬ (∃ l : List ℕ, p.val = addr (i :: l)) → ρ p = ρ' p) :
    (iterUpTo stepQ comp G k i).eval (withTape M ρ) =
      (iterUpTo stepQ comp G k i).eval (withTape M ρ') := by
  apply rnd_iter_local M stepQ comp hlocal G k T ρ ρ' i
  intro j hj l n
  have hinj : ¬ ∃ l' : List ℕ, addr (j :: l) = addr (i :: l') := by
    rintro ⟨l', hl⟩
    simp only [addr, List.foldr_cons] at hl
    have := (Nat.pair_eq_pair.mp (Nat.add_right_cancel hl)).1
    omega
  by_cases hp : addr (j :: l) < T ∧ n < T
  · have hc := hcol ⟨addr (j :: l), hp.1⟩ hinj
    simp only [readTape, dif_pos hp]
    exact congrFun hc ⟨n, hp.2⟩
  · simp only [readTape, dif_neg hp]

-- proof of `rnd_comp_local_cols` by claude-haiku (fallback, compile round 1)
/-- The call of round `i` reads only the columns `addr (i :: _)`.
Proof idea: `hlocal`; for each `l`, `n` use `rnd_readTape_congr` and
`hcol ⟨addr (i :: l), hp⟩ ⟨l, rfl⟩`. -/
theorem rnd_comp_local_cols (M : Model Q ℕ)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (U A0 : Finset (Fin G.n)) (k i T : ℕ) (ρ ρ' : Tape T)
    (hcol : ∀ p : Fin T, (∃ l : List ℕ, p.val = addr (i :: l)) → ρ p = ρ' p) :
    (comp G U A0 k i).eval (withTape M ρ) = (comp G U A0 k i).eval (withTape M ρ') := by
  apply hlocal G U A0 k i T ρ ρ'
  intro l n
  by_cases hp : addr (i :: l) < T ∧ n < T
  · have hc := hcol ⟨addr (i :: l), hp.1⟩ ⟨l, rfl⟩
    simp only [readTape, dif_pos hp]
    exact congrFun hc ⟨n, hp.2⟩
  · simp only [readTape, dif_neg hp]

-- proof of `rnd_indep_round` by claude-haiku (fallback, compile round 1)
/-- The result of the first `i` rounds and the call of round `i` are independent.
Proof idea: `rnd_indep` with `C p = ∃ l, p = addr (i :: l)`; `hA` from
`rnd_iter_local_cols` (rewrite the equal evaluations), `hB` from
`rnd_comp_local_cols`. -/
theorem rnd_indep_round (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (U A0 : Finset (Fin G.n)) (k i T : ℕ) (S : Finset (Fin G.n)) :
    tapeProb T (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S ∧
        (comp G U A0 k i).eval (withTape M ρ) = none) =
      tapeProb T (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S) *
        tapeProb T (fun ρ => (comp G U A0 k i).eval (withTape M ρ) = none) := by
  refine rnd_indep (fun q : ℕ => ∃ l : List ℕ, q = addr (i :: l))
    (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S)
    (fun ρ => (comp G U A0 k i).eval (withTape M ρ) = none) ?_ ?_
  · intro ρ ρ' hc
    simp only [rnd_iter_local_cols M stepQ comp hlocal G k T ρ ρ' i hc]
  · intro ρ ρ' hc
    simp only [rnd_comp_local_cols M comp hlocal G U A0 k i T ρ ρ' hc]

/-! ## One round of the probability bound -/

-- proof of `rnd_none_succ_cases` by claude-haiku (fallback, compile round 2)
/-- If the first `i + 1` rounds fail, the first `i` already failed or round `i`
called the compression step, which failed.
Proof idea: case on the evaluation after `i` rounds: `none` gives the left
disjunct; `some S` with small `A₀` contradicts `h` (`rnd_eval_succ_le`); with large
`A₀`, `rnd_eval_succ_gt` rewrites `h`, giving the right disjunct with this `S`. -/
theorem rnd_none_succ_cases (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (G : Graph) (k i T : ℕ) (ρ : Tape T)
    (h : (iterUpTo stepQ comp G k (i + 1)).eval (withTape M ρ) = none) :
    (iterUpTo stepQ comp G k i).eval (withTape M ρ) = none ∨
      ∃ S : Finset (Fin G.n), (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S ∧
        ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k ∧
        (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
          (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none := by
  cases hA : (iterUpTo stepQ comp G k i).eval (withTape M ρ) with
  | none => exact Or.inl rfl
  | some S =>
    by_cases hc : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k
    · rw [rnd_eval_succ_le M stepQ comp G k i T ρ S hA hc] at h
      simp at h
    · rw [rnd_eval_succ_gt M stepQ comp G k i T ρ S hA hc] at h
      exact Or.inr ⟨S, rfl, hc, h⟩

-- proof of `rnd_round_event_le` by claude-haiku (fallback, compile round 1)
/-- The failure event of round `i` with a fixed earlier result `S` has
probability at most `P(earlier result = S) · ε`.
Proof idea: if `S` solves `G[U_i]` and `¬ |S ∪ {i}| ≤ k`: the event is contained in
`(result = S) ∧ (comp fails)` (`rnd_tapeProb_mono`), which by `rnd_indep_round`
has probability `P(result = S) · P(comp fails) ≤ P(result = S) · ε`
(`mul_le_mul_of_nonneg_left`, `rnd_tapeProb_nonneg`). Otherwise the event is
impossible: `result = S` forces `S` to solve `G[U_i]` (`rnd_sound_iter`), so
`rnd_tapeProb_of_false` gives `0 ≤ P(result = S) · ε` (`mul_nonneg`). -/
theorem rnd_round_event_le (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (k i T : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ S : Finset (Fin G.n), IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k →
      ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k →
      tapeProb T (fun ρ => (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
        (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none) ≤ ε)
    (S : Finset (Fin G.n)) :
    tapeProb T (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S ∧
        ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k ∧
        (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
          (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none) ≤
      tapeProb T (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S) * ε := by
  by_cases hsol : IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k
  · by_cases hc : (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k
    · refine le_trans (le_of_eq (rnd_tapeProb_of_false T _ (fun ρ h => h.2.1 hc))) ?_
      exact mul_nonneg (rnd_tapeProb_nonneg _ _) hε0
    · have hbound := hε S hsol hc
      have hind := rnd_indep_round M stepQ comp hlocal G
        (univ.filter (fun v : Fin G.n => v.val < i + 1))
        (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i T S
      refine le_trans (rnd_tapeProb_mono T _ _ (fun ρ h => ⟨h.1, h.2.2⟩))
        (le_trans (le_of_eq hind) ?_)
      exact mul_le_mul_of_nonneg_left hbound (rnd_tapeProb_nonneg _ _)
  · refine le_trans (le_of_eq (rnd_tapeProb_of_false T _ (fun ρ h =>
      hsol (rnd_sound_iter M stepQ comp Pi hempty hhered hsound G k T ρ i S h.1)))) ?_
    exact mul_nonneg (rnd_tapeProb_nonneg _ _) hε0

-- proof of `rnd_round_bound` by claude-haiku (fallback, compile round 1)
/-- Each round adds at most `ε` to the failure probability.
Proof idea: `rnd_tapeProb_mono` with `rnd_none_succ_cases`, then
`rnd_tapeProb_or_le`; bound the second event by `rnd_tapeProb_exists_le`
(over `S : Finset (Fin G.n)`), each term by `rnd_round_event_le`, pull out `ε`
(`← Finset.sum_mul`) and use `rnd_sum_tapeProb_some_le` with
`mul_le_of_le_one_left hε0`. -/
theorem rnd_round_bound (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (k i T : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ S : Finset (Fin G.n), IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k →
      ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k →
      tapeProb T (fun ρ => (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
        (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none) ≤ ε) :
    tapeProb T (fun ρ => (iterUpTo stepQ comp G k (i + 1)).eval (withTape M ρ) = none) ≤
      tapeProb T (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = none) + ε := by
  have hstep1 : tapeProb T (fun ρ => (iterUpTo stepQ comp G k (i + 1)).eval (withTape M ρ) = none) ≤
      tapeProb T (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = none ∨
        ∃ S : Finset (Fin G.n), (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S ∧
          ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k ∧
          (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
            (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none) :=
    rnd_tapeProb_mono T _ _ (fun ρ h => rnd_none_succ_cases M stepQ comp G k i T ρ h)
  have hsum : tapeProb T (fun ρ => ∃ S : Finset (Fin G.n),
      (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S ∧
        ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k ∧
        (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
          (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none) ≤ ε := by
    refine le_trans (rnd_tapeProb_exists_le T (fun (S : Finset (Fin G.n)) (ρ : Tape T) =>
      (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S ∧
        ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k ∧
        (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
          (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none)) ?_
    calc ∑ S : Finset (Fin G.n), tapeProb T (fun ρ =>
          (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S ∧
            ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k ∧
            (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
              (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none)
        ≤ ∑ S : Finset (Fin G.n), tapeProb T (fun ρ =>
            (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S) * ε :=
          Finset.sum_le_sum (fun S _ => rnd_round_event_le M stepQ comp Pi hempty hhered hsound
            hlocal G k i T ε hε0 hε S)
      _ = (∑ S : Finset (Fin G.n), tapeProb T (fun ρ =>
            (iterUpTo stepQ comp G k i).eval (withTape M ρ) = some S)) * ε :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ε :=
          mul_le_mul_of_nonneg_right (rnd_sum_tapeProb_some_le T
            (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ))) hε0
      _ = ε := one_mul ε
  refine le_trans hstep1 ?_
  refine le_trans (rnd_tapeProb_or_le T _ _) ?_
  linarith [hsum]

-- proof of `rnd_prob_iter` by claude-haiku (fallback, compile round 1)
/-- Failure probability after `i ≤ N` rounds is at most `i · ε` when every
round `i' < N` meets the per-round bound.
Proof idea: induction on `i`; `0`: the event is impossible (`rnd_eval_zero`),
`rnd_tapeProb_of_false`, `simp`. `i + 1 ≤ N`: `rnd_round_bound` with `hε i (by omega)`,
the IH (`i ≤ N`), `push_cast` and `linarith`. -/
theorem rnd_prob_iter (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (k T N : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ i < N, ∀ S : Finset (Fin G.n),
      IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k →
      ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k →
      tapeProb T (fun ρ => (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
        (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none) ≤ ε)
    (i : ℕ) (hi : i ≤ N) :
    tapeProb T (fun ρ => (iterUpTo stepQ comp G k i).eval (withTape M ρ) = none) ≤ i * ε := by
  induction i with
  | zero =>
    have h0 := rnd_tapeProb_of_false T (fun ρ => (iterUpTo stepQ comp G k 0).eval (withTape M ρ) = none)
      (fun ρ h => by simp [rnd_eval_zero M stepQ comp G k T ρ] at h)
    rw [h0]
    simp
  | succ i ih =>
    have h1 := rnd_round_bound M stepQ comp Pi hempty hhered hsound hlocal G k i T ε hε0
      (fun S hS hc => hε i (by omega) S hS hc)
    have h2 := ih (by omega)
    have h3 : ((i : ℝ) + 1) * ε = (i : ℝ) * ε + ε := by ring
    push_cast
    linarith

/-! ## Completeness of the rounds and the threshold -/

-- proof of `rnd_isSolOn_restrict` by claude-haiku (fallback, compile round 1)
/-- A solution of `G` restricts to a solution of `G[U]`.
Proof idea: `⟨inter_subset_right, (card_le_card inter_subset_left).trans hS.2.1,
hhered _ _ _ h hS.2.2⟩` with `h : U \ (S ∩ U) ⊆ univ \ S` (`intro v`; `simp`;
`tauto`). -/
theorem rnd_isSolOn_restrict (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (G : Graph) (k : ℕ) (S U : Finset (Fin G.n)) (hS : IsSolOn Pi G univ S k) :
    IsSolOn Pi G U (S ∩ U) k := by
  have h : U \ (S ∩ U) ⊆ univ \ S := by
    intro v hv
    simp only [mem_sdiff, mem_inter, mem_univ, true_and] at hv ⊢
    tauto
  refine ⟨inter_subset_right, (card_le_card inter_subset_left).trans hS.2.1, ?_⟩
  exact hhered G _ _ h hS.2.2

-- proof of `rnd_exists_T0` by claude-haiku (fallback, compile round 1)
/-- One threshold `T₀` serves all rounds `i < n` and all earlier results `S`.
Proof idea: `rnd_uniform_T0` on `α = Fin G.n × Finset (Fin G.n)` with
`P (i, S) T` the implication of the claim. For each pair: if `S` solves
`G[U_i]` and `|S ∪ {i}| > k`, `hcomplete` applies (input by `rnd_compPre_succ`,
a solution `S* ∩ U_{i+1}` by `rnd_isSolOn_restrict`), giving a `T₀` and, via
`rnd_none_le_of_ge`, the bound; otherwise take `T₀ = 0` (the implication is
vacuous). Then convert `i < G.n` to `⟨i, hi⟩ : Fin G.n`. -/
theorem rnd_exists_T0 (M : Model Q ℕ)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hcomplete : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k → (∃ S, IsSolOn Pi G U S k) →
      ∃ T₀, ∀ T ≥ T₀, 1 - 1 / (3 * G.n : ℝ) ≤
        tapeProb T (fun ρ => (comp G U A0 k r).eval (withTape M ρ) ≠ none))
    (G : Graph) (k : ℕ) (hsol : ∃ S, IsSolOn Pi G univ S k) :
    ∃ T₀, ∀ T ≥ T₀, ∀ i < G.n, ∀ S : Finset (Fin G.n),
      IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < i)) S k →
      ¬ (S ∪ univ.filter (fun v : Fin G.n => v.val = i)).card ≤ k →
      tapeProb T (fun ρ => (comp G (univ.filter (fun v : Fin G.n => v.val < i + 1))
        (S ∪ univ.filter (fun v : Fin G.n => v.val = i)) k i).eval (withTape M ρ) = none) ≤
        1 / (3 * G.n : ℝ) := by
  obtain ⟨Ss, hSs⟩ := hsol
  obtain ⟨T₀, hT₀⟩ := rnd_uniform_T0 (fun (a : Fin G.n × Finset (Fin G.n)) (T : ℕ) =>
      IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < a.1.val)) a.2 k →
      ¬ (a.2 ∪ univ.filter (fun v : Fin G.n => v.val = a.1.val)).card ≤ k →
      tapeProb T (fun ρ => (comp G (univ.filter (fun v : Fin G.n => v.val < a.1.val + 1))
        (a.2 ∪ univ.filter (fun v : Fin G.n => v.val = a.1.val)) k a.1.val).eval
          (withTape M ρ) = none) ≤ 1 / (3 * G.n : ℝ))
    (fun a => by
      by_cases hS : IsSolOn Pi G (univ.filter (fun v : Fin G.n => v.val < a.1.val)) a.2 k
      · by_cases hc : (a.2 ∪ univ.filter (fun v : Fin G.n => v.val = a.1.val)).card ≤ k
        · exact ⟨0, fun T _ _ hc' => absurd hc hc'⟩
        · have hpre := rnd_compPre_succ Pi hhered G k a.1.val a.2 hS hc
          obtain ⟨T₁, hT₁⟩ := hcomplete G _ _ k a.1.val hpre
            ⟨Ss ∩ univ.filter (fun v : Fin G.n => v.val < a.1.val + 1),
              rnd_isSolOn_restrict Pi hhered G k Ss _ hSs⟩
          exact ⟨T₁, fun T hT _ _ => rnd_none_le_of_ge T _ _ (hT₁ T hT)⟩
      · exact ⟨0, fun T _ hS' _ => absurd hS' hS⟩)
  exact ⟨T₀, fun T hT i hi S hS hc => hT₀ T hT (⟨i, hi⟩, S) hS hc⟩

-- proof of `rnd_prob_final` by claude-haiku (fallback, compile round 1)
/-- Success probability of `iterComp` (second conjunct of the target).
Proof idea: take `T₀` from `rnd_exists_T0`; for `T ≥ T₀` apply
`rnd_prob_iter` with `N = G.n`, `ε = 1/(3n)` (non-negative by `positivity`),
`i = G.n`, giving failure `≤ n · 1/(3n) ≤ 1/3` (`rnd_n_mul_eps_le`); conclude by
`rnd_ne_none_ge` (with `ε = 1/3`, `unfold iterComp`) and `norm_num`/`linarith`. -/
theorem rnd_prob_final (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (hcomplete : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k → (∃ S, IsSolOn Pi G U S k) →
      ∃ T₀, ∀ T ≥ T₀, 1 - 1 / (3 * G.n : ℝ) ≤
        tapeProb T (fun ρ => (comp G U A0 k r).eval (withTape M ρ) ≠ none))
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (G : Graph) (k : ℕ) (hsol : ∃ S, IsSolOn Pi G univ S k) :
    ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
      tapeProb T (fun ρ => (iterComp stepQ comp G k).eval (withTape M ρ) ≠ none) := by
  obtain ⟨T₀, hT₀⟩ := rnd_exists_T0 M comp Pi hhered hcomplete G k hsol
  refine ⟨T₀, fun T hT => ?_⟩
  have hε0 : (0 : ℝ) ≤ 1 / (3 * G.n : ℝ) := by positivity
  have hp := rnd_prob_iter M stepQ comp Pi hempty hhered hsound hlocal G k T G.n
    (1 / (3 * G.n : ℝ)) hε0 (hT₀ T hT) G.n le_rfl
  have hiter : tapeProb T (fun ρ => (iterUpTo stepQ comp G k G.n).eval (withTape M ρ) = none)
      ≤ 1 / 3 := le_trans hp (rnd_n_mul_eps_le G.n)
  have hne := rnd_ne_none_ge T (fun ρ => (iterComp stepQ comp G k).eval (withTape M ρ))
    (1 / 3) hiter
  have h23 : (2 / 3 : ℝ) = 1 - 1 / 3 := by norm_num
  rw [h23]
  exact hne

-- proof of `rnd_time_final` by claude-haiku (fallback, compile round 1)
/-- Time of `iterComp` (third conjunct of the target).
Proof idea: `unfold iterComp`; `rnd_time_iter` with `i = G.n`. -/
theorem rnd_time_final (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop) (f : Graph → ℕ → ℝ)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (htime : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k → (((comp G U A0 k r).time (withTape M ρ) : ℕ) : ℝ) ≤ f G k)
    (hfnn : ∀ G k, 0 ≤ f G k)
    (G : Graph) (k T : ℕ) (ρ : Tape T) :
    (((iterComp stepQ comp G k).time (withTape M ρ) : ℕ) : ℝ) ≤
      G.n * ((M.cost (stepQ G) : ℝ) + f G k) := by
  unfold iterComp
  exact rnd_time_iter M stepQ comp Pi f hempty hhered hsound htime hfnn G k T ρ G.n

namespace Proved

/-- `lem:itercomp`, randomized form (restated; see `Randomized.lean`).
Assembled from `rnd_sound_final`, `rnd_prob_final` and `rnd_time_final`. -/
theorem itercomp_random (M : Model Q ℕ) (stepQ : Graph → Q Unit)
    (comp : (G : Graph) → Finset (Fin G.n) → Finset (Fin G.n) → ℕ → ℕ →
      Prog (WithCoins Q) (Option (Finset (Fin G.n))))
    (Pi : (G : Graph) → Finset (Fin G.n) → Prop) (f : Graph → ℕ → ℝ)
    (hempty : ∀ G : Graph, Pi G ∅)
    (hhered : ∀ (G : Graph) (X Y : Finset (Fin G.n)), Y ⊆ X → Pi G X → Pi G Y)
    (hsound : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k →
      match (comp G U A0 k r).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G U S k)
    (hcomplete : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k → (∃ S, IsSolOn Pi G U S k) →
      ∃ T₀, ∀ T ≥ T₀, 1 - 1 / (3 * G.n : ℝ) ≤
        tapeProb T (fun ρ => (comp G U A0 k r).eval (withTape M ρ) ≠ none))
    (hlocal : ∀ (G : Graph) (U A0 : Finset (Fin G.n)) (k r T : ℕ) (ρ ρ' : Tape T),
      (∀ (l : List ℕ) (n : ℕ), readTape ρ (addr (r :: l)) n = readTape ρ' (addr (r :: l)) n) →
      (comp G U A0 k r).eval (withTape M ρ) = (comp G U A0 k r).eval (withTape M ρ'))
    (htime : ∀ (T : ℕ) (ρ : Tape T) (G : Graph) (U A0 : Finset (Fin G.n)) (k r : ℕ),
      CompPre Pi G U A0 k → (((comp G U A0 k r).time (withTape M ρ) : ℕ) : ℝ) ≤ f G k)
    (hfnn : ∀ G k, 0 ≤ f G k) :
    (∀ (G : Graph) (k T : ℕ) (ρ : Tape T),
      match (iterComp stepQ comp G k).eval (withTape M ρ) with
      | none => True
      | some S => IsSolOn Pi G univ S k) ∧
    (∀ (G : Graph) (k : ℕ), (∃ S, IsSolOn Pi G univ S k) →
      ∃ T₀, ∀ T ≥ T₀, (2 / 3 : ℝ) ≤
        tapeProb T (fun ρ => (iterComp stepQ comp G k).eval (withTape M ρ) ≠ none)) ∧
    (∀ (G : Graph) (k T : ℕ) (ρ : Tape T),
      (((iterComp stepQ comp G k).time (withTape M ρ) : ℕ) : ℝ) ≤
        G.n * ((M.cost (stepQ G) : ℝ) + f G k)) := by
  exact ⟨fun G k T ρ => rnd_sound_final M stepQ comp Pi hempty hhered hsound G k T ρ,
    fun G k hsol => rnd_prob_final M stepQ comp Pi hempty hhered hsound hcomplete hlocal G k hsol,
    fun G k T ρ => rnd_time_final M stepQ comp Pi f hempty hhered hsound htime hfnn G k T ρ⟩

end Proved

end IterComp

end SubexpDeletion
