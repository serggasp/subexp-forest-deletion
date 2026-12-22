module

public import SubexpDeletion.Subdivide

@[expose] public section

/-!
# Correctness of the compression step and of iterative compression

For an admissible model `M`, `FVSAlg.tryGuesses`, `FVSAlg.compress` and
`FVSAlg.upTo` are correct. The compression precondition on `(G[U], A₀, k)`
is exactly `CCLPre G U A₀ k` (`G[U]` simple, `A₀ ⊆ U`, `|A₀| = k + 1`,
`G[U \ A₀]` a forest); each guess `Y` then satisfies the precondition of the
kernel call (`cclPre_guess`).
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

open FVSAlg

-- proof of `cclPre_guess` by claude-haiku (fallback, compile round 1)
/-- Each guess satisfies `CCLPre`: for `Y ⊆ A₀` with `|Y| ≤ k`,
`G[U \ Y]` is simple, `A₀ \ Y ⊆ U \ Y`, `|A₀ \ Y| = k + 1 - |Y| = (k - |Y|) + 1`
and `(U \ Y) \ (A₀ \ Y) = U \ A₀` is a forest. -/
theorem cclPre_guess {G : Graph} {U A0 Y : Finset (Fin G.n)} {k : ℕ}
    (h : CCLPre G U A0 k) (hY : Y ⊆ A0) (hYk : Y.card ≤ k) :
    CCLPre G (U \ Y) (A0 \ Y) (k - Y.card) := by
  obtain ⟨hs, hA, hc, hf⟩ := h
  have hsub : A0 \ Y ⊆ U \ Y := Finset.sdiff_subset_sdiff hA subset_rfl
  have hset : (U \ Y) \ (A0 \ Y) = U \ A0 := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxU, hxY⟩, hx⟩
      exact ⟨hxU, fun hxA => hx ⟨hxA, hxY⟩⟩
    · rintro ⟨hxU, hxA⟩
      exact ⟨⟨hxU, fun hxY => hxA (hY hxY)⟩, fun h' => hxA h'.1⟩
  have hcard : (A0 \ Y).card = k - Y.card + 1 := by
    rw [Finset.card_sdiff_of_subset hY, hc]
    omega
  refine ⟨Graph.simpleOn_mono hs Finset.sdiff_subset, hsub, hcard, ?_⟩
  rw [hset]
  exact hf

-- proof of `isFVSOn_union_of_disjointSol` by claude-haiku (fallback, compile round 1)
/-- A solution of the guess instance plus the guess is a solution:
`|S ∪ Y| ≤ |S| + |Y| ≤ (k - |Y|) + |Y| = k`, `S ∪ Y ⊆ U` and
`U \ (S ∪ Y) = (U \ Y) \ S`. -/
theorem isFVSOn_union_of_disjointSol {G : Graph} {U A0 Y S : Finset (Fin G.n)} {k : ℕ}
    (hYU : Y ⊆ U) (hYk : Y.card ≤ k)
    (hS : G.IsDisjointSol (U \ Y) (A0 \ Y) (k - Y.card) S) :
    (S ∪ Y).card ≤ k ∧ G.IsFVSOn U (S ∪ Y) := by
  unfold Graph.IsDisjointSol Graph.IsFVSOn at hS
  obtain ⟨-, hcard, hSsub, hpi⟩ := hS
  have hSU : S ⊆ U := fun x hx => (Finset.mem_sdiff.mp (hSsub hx)).1
  have hset : U \ (S ∪ Y) = (U \ Y) \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxU, h⟩
      exact ⟨⟨hxU, fun hxY => h (Or.inr hxY)⟩, fun hxS => h (Or.inl hxS)⟩
    · rintro ⟨⟨hxU, hxY⟩, hxS⟩
      exact ⟨hxU, fun h => h.elim hxS hxY⟩
  constructor
  · have := Finset.card_union_le S Y
    omega
  · unfold Graph.IsFVSOn
    refine ⟨Finset.union_subset hSU hYU, ?_⟩
    rw [hset]
    exact hpi

-- proof of `disjointSol_of_isFVSOn` by claude-haiku (fallback, compile round 2)
/-- A solution `S` of size `≤ k` gives a solution `S \ A₀` of the guess
instance for the right guess `Y = S ∩ A₀`:
`|S \ A₀| = |S| - |S ∩ A₀| ≤ k - |S ∩ A₀|`, and
`(U \ (S ∩ A₀)) \ (S \ A₀) = U \ S`. -/
theorem disjointSol_of_isFVSOn {G : Graph} {U A0 S : Finset (Fin G.n)} {k : ℕ}
    (hS : G.IsFVSOn U S) (hk : S.card ≤ k) :
    G.IsDisjointSol (U \ (S ∩ A0)) (A0 \ (S ∩ A0)) (k - (S ∩ A0).card) (S \ A0) := by
  unfold Graph.IsFVSOn at hS
  obtain ⟨hSU, hpi⟩ := hS
  have hset : (U \ (S ∩ A0)) \ (S \ A0) = U \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hxU, h1⟩, h2⟩
      refine ⟨hxU, fun hxS => ?_⟩
      by_cases hxA : x ∈ A0
      · exact h1 ⟨hxS, hxA⟩
      · exact h2 ⟨hxS, hxA⟩
    · rintro ⟨hxU, hxS⟩
      exact ⟨⟨hxU, fun h => hxS h.1⟩, fun h => hxS h.1⟩
  unfold Graph.IsDisjointSol Graph.IsFVSOn
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx').1
  · have := Finset.card_sdiff_add_card_inter S A0
    omega
  · refine ⟨fun x hx => ?_, ?_⟩
    · have hxS := Finset.mem_sdiff.mp hx
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨hSU hxS.1, fun h => hxS.2 h.2⟩
    · rw [hset]
      exact hpi

-- proof of `tryGuesses_sound` by claude-haiku (fallback, compile round 4)
/-- Soundness of `tryGuesses`: under the compression precondition, with all
guesses `Y ⊆ A₀`, `|Y| ≤ k`, a returned set is a solution. By induction on
the list: a successful guess has a kernel (`ccl_correct` via
`cclPre_guess`), the Wu–Wang answer `S'` with `|S'| ≤ k'` is a kernel
solution (`ww_correct`, since `G'[U']` is simple and `X' ⊆ U'`), it lifts to a
solution of the guess instance, and `isFVSOn_union_of_disjointSol`
applies. -/
theorem tryGuesses_sound (M : Model FVSOps ℕ) (hM : Admissible M) {G : Graph}
    {U A0 : Finset (Fin G.n)} {k : ℕ} (hpre : CCLPre G U A0 k)
    (Ys : List (Finset (Fin G.n))) (hYs : ∀ Y ∈ Ys, Y ⊆ A0 ∧ Y.card ≤ k)
    {S : Finset (Fin G.n)} (h : (tryGuesses G U A0 k Ys).eval M = some S) :
    S.card ≤ k ∧ G.IsFVSOn U S := by
  revert hYs h
  induction Ys with
  | nil =>
    intro hYs h
    simp only [FVSAlg.tryGuesses, Prog.eval_pure] at h
    cases h
  | cons Y Ys ih =>
    intro hYs h
    have hY := hYs Y (by simp)
    have hYs' : ∀ Y' ∈ Ys, Y' ⊆ A0 ∧ Y'.card ≤ k :=
      fun Y' hY' => hYs Y' (List.mem_cons_of_mem _ hY')
    have hpreY := cclPre_guess hpre hY.1 hY.2
    have hYU : Y ⊆ U := hY.1.trans hpre.2.1
    simp only [FVSAlg.tryGuesses, Prog.eval_bind, Prog.eval_lift, Prog.eval_pure] at h
    split at h
    · exact ih hYs' h
    · rename_i K hK
      obtain ⟨hk', hsimp, hX, -, -, hlift⟩ := hM.ccl_correct _ _ _ _ hpreY K hK
      have hww := hM.ww_correct K.G' K.U' K.X' hsimp hX
      simp only [Prog.eval_bind, Prog.eval_lift, Prog.eval_pure] at h
      split at h
      · exact ih hYs' h
      · rename_i S' hS'
        simp only [hS'] at hww
        split at h
        · rename_i hcond
          have hd : K.G'.IsDisjointSol K.U' K.X' K.k' S' := ⟨hww.1, hcond, hww.2.1⟩
          have hl := hlift S' hd
          simp only [Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, Option.some.injEq] at h
          subst h
          exact isFVSOn_union_of_disjointSol hYU hY.2 hl
        · exact ih hYs' h

-- proof of `tryGuesses_complete` by claude-haiku (fallback, compile round 2)
/-- Completeness of `tryGuesses`: if it returns `none`, no guess instance has
a solution. By induction on the list: if the guess instance of `Y` has a
solution, the kernel is not `none` (`ccl_no`), the kernel instance has a
solution (`ccl_correct`), so Wu–Wang returns a minimum one `S'` with
`|S'| ≤ k'` (`ww_correct`) and the result is `some`. -/
theorem tryGuesses_complete (M : Model FVSOps ℕ) (hM : Admissible M) {G : Graph}
    {U A0 : Finset (Fin G.n)} {k : ℕ} (hpre : CCLPre G U A0 k)
    (Ys : List (Finset (Fin G.n))) (hYs : ∀ Y ∈ Ys, Y ⊆ A0 ∧ Y.card ≤ k)
    (h : (tryGuesses G U A0 k Ys).eval M = none) :
    ∀ Y ∈ Ys, ¬ ∃ S, G.IsDisjointSol (U \ Y) (A0 \ Y) (k - Y.card) S := by
  revert hYs h
  induction Ys with
  | nil =>
    intro hYs h Y' hY'
    simp at hY'
  | cons Y Ys ih =>
    intro hYs h
    have hY := hYs Y (by simp)
    have hYs' : ∀ Y' ∈ Ys, Y' ⊆ A0 ∧ Y'.card ≤ k :=
      fun Y' hY' => hYs Y' (List.mem_cons_of_mem _ hY')
    have hpreY := cclPre_guess hpre hY.1 hY.2
    simp only [FVSAlg.tryGuesses, Prog.eval_bind, Prog.eval_lift, Prog.eval_pure] at h
    have hrest : (tryGuesses G U A0 k Ys).eval M = none := by
      split at h
      · exact h
      · simp only [Prog.eval_bind, Prog.eval_lift, Prog.eval_pure] at h
        split at h
        · exact h
        · split at h
          · simp at h
          · exact h
    intro Y' hY' hex
    rcases List.mem_cons.mp hY' with hYe | hY''
    · rw [hYe] at hex
      obtain ⟨S, hS⟩ := hex
      split at h
      · rename_i hK
        exact hM.ccl_no _ _ _ _ hpreY hK ⟨S, hS⟩
      · rename_i K hK
        obtain ⟨-, hsimp, hX, -, hiff, -⟩ := hM.ccl_correct _ _ _ _ hpreY K hK
        obtain ⟨S', hS'⟩ := hiff.mp ⟨S, hS⟩
        have hww := hM.ww_correct K.G' K.U' K.X' hsimp hX
        simp only [Prog.eval_bind, Prog.eval_lift, Prog.eval_pure] at h
        split at h
        · rename_i hW
          simp only [hW] at hww
          exact hww ⟨S', hS'.1, hS'.2.2⟩
        · rename_i S'' hW
          simp only [hW] at hww
          split at h
          · simp at h
          · rename_i hcond
            have hmin := hww.2.2 S' hS'.1 hS'.2.2
            exact hcond (le_trans hmin hS'.2.1)
    · exact ih hYs' hrest Y' hY'' hex

-- proof of `compress_correct` by claude-haiku (fallback, compile round 1)
/-- Correctness of `compress` under the compression precondition: the guesses
are all `Y ⊆ A₀` with `|Y| ≤ k`; `tryGuesses_sound` gives the `some` case, and
`tryGuesses_complete` with `disjointSol_of_isFVSOn` (guess `S ∩ A₀`, which is
in the list since `|S ∩ A₀| ≤ |S| ≤ k`) gives the `none` case. -/
theorem compress_correct (M : Model FVSOps ℕ) (hM : Admissible M) {G : Graph}
    {U A0 : Finset (Fin G.n)} {k : ℕ} (hpre : CCLPre G U A0 k) :
    match (compress G U A0 k).eval M with
    | none => ¬ ∃ S, S.card ≤ k ∧ G.IsFVSOn U S
    | some S => S.card ≤ k ∧ G.IsFVSOn U S := by
  have hYs : ∀ Y ∈ (A0.powerset.filter (fun Y => Y.card ≤ k)).toList,
      Y ⊆ A0 ∧ Y.card ≤ k := by
    intro Y hY
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hY
    exact ⟨hY.1, hY.2⟩
  unfold FVSAlg.compress
  split
  · rename_i hn
    rintro ⟨S, hSk, hS⟩
    have hmem : S ∩ A0 ∈ (A0.powerset.filter (fun Y => Y.card ≤ k)).toList := by
      rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, (Finset.card_le_card Finset.inter_subset_left).trans hSk⟩
    exact tryGuesses_complete M hM hpre _ hYs hn (S ∩ A0) hmem
      ⟨S \ A0, disjointSol_of_isFVSOn hS hSk⟩
  · rename_i S hS_eq
    exact tryGuesses_sound M hM hpre _ hYs hS_eq

-- proof of `upTo_round` by claude-haiku (fallback, compile round 2)
/-- One round of iterative compression: if `S` is a solution of size `≤ k`
for `G[U ∩ {v < i}]`, then `A₀ = S ∪ (U ∩ {v = i})` has at most `k + 1`
elements and is an FVS of `G[U ∩ {v < i + 1}]`
(`(U ∩ {v < i+1}) \ A₀ = (U ∩ {v < i}) \ S`). -/
theorem upTo_round {G : Graph} {U S : Finset (Fin G.n)} {k i : ℕ}
    (hS : G.IsFVSOn (U.filter (fun v => v.val < i)) S) (hk : S.card ≤ k) :
    (S ∪ U.filter (fun v => v.val = i)).card ≤ k + 1 ∧
      G.IsFVSOn (U.filter (fun v => v.val < i + 1)) (S ∪ U.filter (fun v => v.val = i)) := by
  unfold Graph.IsFVSOn at hS ⊢
  obtain ⟨hSV, hpi⟩ := hS
  have hF : (U.filter (fun v => v.val = i)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb =>
      Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
  have hcu := Finset.card_union_le S (U.filter (fun v => v.val = i))
  have hset : (U.filter (fun v => v.val < i + 1)) \ (S ∪ U.filter (fun v => v.val = i))
      = U.filter (fun v => v.val < i) \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxU, hlt⟩, hx⟩
      refine ⟨⟨hxU, ?_⟩, fun hxS => hx (Or.inl hxS)⟩
      have : x.val ≠ i := fun h => hx (Or.inr ⟨hxU, h⟩)
      omega
    · rintro ⟨⟨hxU, hlt⟩, hxS⟩
      refine ⟨⟨hxU, by omega⟩, ?_⟩
      rintro (h | ⟨_, h⟩)
      · exact hxS h
      · omega
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have h' := hSV h
      simp only [Finset.mem_filter] at h' ⊢
      exact ⟨h'.1, by omega⟩
    · simp only [Finset.mem_filter] at h ⊢
      exact ⟨h.1, by omega⟩
  · rw [hset]
    exact hpi

-- proof of `upTo_correct` by claude-haiku (fallback, compile round 2)
/-- Correctness of iterative compression: on a simple `G[U]`, after `i`
rounds `upTo` returns a solution of size `≤ k` for `G[U ∩ {v < i}]`, or
`none` if there is none. Induction on `i`; for `i = 0` the answer is `∅`. In
round `i + 1`: `none` propagates by heredity (`Graph.isFVSOn_mono`); if
`|A₀| ≤ k` then `A₀` is a solution (`upTo_round`); otherwise `|A₀| = k + 1`,
`CCLPre` holds (`Graph.simpleOn_mono`, `upTo_round`) and `compress_correct`
applies. -/
theorem upTo_correct (M : Model FVSOps ℕ) (hM : Admissible M) {G : Graph}
    {U : Finset (Fin G.n)} (hU : G.SimpleOn U) (k i : ℕ) :
    match (upTo G U k i).eval M with
    | none => ¬ ∃ S, S.card ≤ k ∧ G.IsFVSOn (U.filter (fun v => v.val < i)) S
    | some S => S.card ≤ k ∧ G.IsFVSOn (U.filter (fun v => v.val < i)) S := by
  induction i with
  | zero =>
    have hempty : U.filter (fun v : Fin G.n => v.val < 0) = ∅ := by
      ext v
      simp
    simp only [FVSAlg.upTo, Prog.eval_pure, hempty]
    unfold Graph.IsFVSOn
    refine ⟨by simp, subset_refl _, ?_⟩
    intro v hv
    simp at hv
  | succ i ih =>
    rcases hr : (upTo G U k i).eval M with _ | S
    · simp only [hr] at ih
      simp only [FVSAlg.upTo, Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, hr]
      rintro ⟨S, hSk, hS⟩
      have hsub : U.filter (fun v => v.val < i) ⊆ U.filter (fun v => v.val < i + 1) := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, by omega⟩
      exact ih ⟨S ∩ U.filter (fun v => v.val < i),
        (Finset.card_le_card Finset.inter_subset_left).trans hSk, Graph.isFVSOn_mono hS hsub⟩
    · simp only [hr] at ih
      obtain ⟨hSk, hS⟩ := ih
      have hround := upTo_round hS hSk
      have hrd := hround.2
      unfold Graph.IsFVSOn at hrd
      obtain ⟨hX, hF⟩ := hrd
      simp only [FVSAlg.upTo, Prog.eval_bind, Prog.eval_lift, Prog.eval_pure, hr]
      by_cases hc : (S ∪ U.filter (fun v => v.val = i)).card ≤ k
      · simp only [hc, ↓reduceIte, Prog.eval_pure]
        exact ⟨trivial, hround.2⟩
      · simp only [hc, ↓reduceIte]
        have hpre : CCLPre G (U.filter (fun v => v.val < i + 1))
            (S ∪ U.filter (fun v => v.val = i)) k := by
          unfold CCLPre
          exact ⟨Graph.simpleOn_mono hU (Finset.filter_subset _ _), hX,
            by have := hround.1; omega, hF⟩
        exact compress_correct M hM hpre

end SubexpDeletion
