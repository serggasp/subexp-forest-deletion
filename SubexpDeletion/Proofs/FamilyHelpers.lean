module

public import SubexpDeletion.Family
public import SubexpDeletion.Forest
public import SubexpDeletion.Proofs.ExcessNonneg
public import SubexpDeletion.Proofs.MarkersExists
public import SubexpDeletion.Proofs.MarkersParity

@[expose] public section

/-!
# General graph and finset facts for `lem:family`

Helpers for `SubexpDeletion/Proofs/FamilyMain.lean`. Everything here is about
an arbitrary multigraph `G : MGraph V E`; nothing mentions the family `F(G, B)`.

Reused from the imports (do not restate):
* `inPi_zero_mono_mem_edgesIn`, `inPi_zero_mono_mem_compVerts`,
  `inPi_zero_mono_mem_compEdges` (membership in `edgesIn`, `compVerts`,
  `compEdges`), `inPi_zero_mono_K` (in a component, the edges not inside a
  nonempty `W` are at least the vertices outside `W`) — `Forest.lean`;
* `mp_ec_reach`, `mp_ec_compVerts`, `mp_ec_of_adj` (edge-closed sets) —
  `Proofs/MarkersParity.lean`;
* `numComp_le_of_meets`, `rep_exists` — `Proofs/MarkersExists.lean`;
* `excess_nonneg` — `Proofs/ExcessNonneg.lean`.

The edge-subgraph of `G` with edge set `F : Finset E` is written
`(⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F})`; `MGraph.G'` of `Family.lean`
is literally this graph for `F = edgesG' U B F'`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SubexpDeletion

namespace MGraph

/-! ### Generic finset and simple graph facts -/

/-- If every element of `X` has the same `f`-value as some element of `M`, then
`|f(X)| ≤ |M|`.
Proof: `X.image f ⊆ M.image f` (take `x`, get `m ∈ M` with `f m = f x`), so
`card_le_card` and then `card_image_le`. -/
theorem famImageCard_le_of_cover {α β : Type*} [DecidableEq β] (f : α → β) (X M : Finset α)
    (h : ∀ x ∈ X, ∃ m ∈ M, f m = f x) : (X.image f).card ≤ M.card := by
  calc (X.image f).card ≤ (M.image f).card := by
        apply card_le_card
        intro b hb
        rw [mem_image] at hb ⊢
        obtain ⟨x, hx, rfl⟩ := hb
        obtain ⟨m, hm, hfm⟩ := h x hx
        exact ⟨m, hm, hfm⟩
    _ ≤ M.card := card_image_le

-- proof of `famReps` by claude-haiku (fallback, compile round 1)
/-- Representatives through a prescribed element: for `z ∈ X` there is
`R ⊆ X` with `z ∈ R`, `|R| ≤ |f(X)|`, and every `x ∈ X` has the same
`f`-value as some `r ∈ R`.
Proof idea: for each `b ∈ X.image f` choose a preimage in `X`, taking `z` for
`b = f z` (e.g. `R = (X.image f).image g` with
`g b = if b = f z then z else Classical.choose ...`, the choice from
`mem_image`). Then `R ⊆ X`, `z = g (f z) ∈ R`, `|R| ≤ |X.image f|` by
`card_image_le`, and for `x ∈ X` take `r = g (f x)`. -/
theorem famReps {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (X : Finset α)
    {z : α} (hz : z ∈ X) :
    ∃ R ⊆ X, z ∈ R ∧ R.card ≤ (X.image f).card ∧ ∀ x ∈ X, ∃ r ∈ R, f r = f x := by
  classical
  have hex : ∃ g : β → α, g (f z) = z ∧
      ∀ b, (∃ x ∈ X, f x = b) → g b ∈ X ∧ f (g b) = b := by
    refine ⟨fun b => if f z = b then z else if hb : ∃ x ∈ X, f x = b then Classical.choose hb else z,
      ?_, ?_⟩
    · simp
    · intro b hb
      by_cases h1 : f z = b
      · subst h1
        simp [hz]
      · simp only [if_neg h1, dif_pos hb]
        exact ⟨(Classical.choose_spec hb).1, (Classical.choose_spec hb).2⟩
  obtain ⟨g, hgz, hg⟩ := hex
  refine ⟨(X.image f).image g, ?_, ?_, card_image_le, ?_⟩
  · intro r hr
    rw [mem_image] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    rw [mem_image] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    exact (hg (f x) ⟨x, hx, rfl⟩).1
  · rw [mem_image]
    exact ⟨f z, mem_image_of_mem f hz, hgz⟩
  · intro x hx
    refine ⟨g (f x), mem_image_of_mem g (mem_image_of_mem f hx), ?_⟩
    exact (hg (f x) ⟨x, hx, rfl⟩).2

-- proof of `famReach_split` by claude-haiku (fallback, compile round 2)
/-- Splitting a path at an extra edge: if every `B`-edge is an `A`-edge or the
edge `uv`, then a `B`-path from `a` to `b` gives an `A`-path from `a` to `b`,
to `u` or to `v`.
Proof: `SimpleGraph.reachable_iff_reflTransGen`, then induction on
`Relation.ReflTransGen` (the `tail` form). Base: `A.Reachable a a`. Step
`a ⇝ c`, `B.Adj c b`: if `A.Reachable a c` and `A.Adj c b`, extend; if
`s(c, b) = s(u, v)` then `c = u` or `c = v` (`Sym2.eq_iff`), so the
`A`-path to `c` is one to `u` or `v`; the other two cases carry over. -/
theorem famReach_split {W : Type*} (A B : SimpleGraph W) {u v : W}
    (hB : ∀ x y, B.Adj x y → A.Adj x y ∨ s(x, y) = s(u, v)) {a b : W}
    (h : B.Reachable a b) :
    A.Reachable a b ∨ A.Reachable a u ∨ A.Reachable a v := by
  have key : ∀ c, Relation.ReflTransGen B.Adj a c →
      (A.Reachable a c ∨ A.Reachable a u ∨ A.Reachable a v) := by
    intro c hc
    induction hc with
    | refl => exact Or.inl (SimpleGraph.Reachable.refl a)
    | tail hab hbc ih =>
      rename_i m c
      rcases ih with hr | hr | hr
      · rcases hB _ _ hbc with hA | hs
        · exact Or.inl (hr.trans hA.reachable)
        · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl (h1 ▸ hr))
          · exact Or.inr (Or.inr (h1 ▸ hr))
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr hr)
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  exact key b h

open Classical in
/-- Adding one edge `uv` (with `u ∈ X`) merges at most two components:
`|X / A| ≤ |X / B| + 1` when every `B`-edge is an `A`-edge or `uv`.
Proof: `famReps` with `f = B.connectedComponentMk` and `z = u` gives `R`. Put
`M = insert v R`. For `x ∈ X` pick `r ∈ R` in the `B`-class of `x`, so
`B.Reachable x r` (`ConnectedComponent.eq`); `famReach_split` gives an
`A`-path from `x` to `r`, `u` or `v`, all in `M`. Then
`famImageCard_le_of_cover` with `f = A.connectedComponentMk` and
`card_insert_le`. -/
theorem famNumComp_addEdge {W : Type*} [DecidableEq W] (A B : SimpleGraph W) (X : Finset W)
    {u v : W} (hu : u ∈ X) (hB : ∀ x y, B.Adj x y → A.Adj x y ∨ s(x, y) = s(u, v)) :
    (X.image A.connectedComponentMk).card ≤ (X.image B.connectedComponentMk).card + 1 := by
  obtain ⟨R, -, huR, hRc, hR⟩ := famReps B.connectedComponentMk X hu
  have hcov : ∀ x ∈ X, ∃ m ∈ insert v R, A.connectedComponentMk m = A.connectedComponentMk x := by
    intro x hx
    obtain ⟨r, hr, hrx⟩ := hR x hx
    have hxr : B.Reachable x r := (SimpleGraph.ConnectedComponent.eq.mp hrx).symm
    rcases famReach_split A B hB hxr with h | h | h
    · exact ⟨r, mem_insert_of_mem hr, (SimpleGraph.ConnectedComponent.eq.mpr h).symm⟩
    · exact ⟨u, mem_insert_of_mem huR, (SimpleGraph.ConnectedComponent.eq.mpr h).symm⟩
    · exact ⟨v, mem_insert_self _ _, (SimpleGraph.ConnectedComponent.eq.mpr h).symm⟩
  calc (X.image A.connectedComponentMk).card ≤ (insert v R).card :=
        famImageCard_le_of_cover _ _ _ hcov
    _ ≤ R.card + 1 := card_insert_le _ _
    _ ≤ (X.image B.connectedComponentMk).card + 1 := by omega

-- proof of `famIsolated_reach` by claude-haiku (fallback, compile round 1)
/-- A vertex without neighbours only reaches itself.
Proof: take a walk `p : A.Walk x w` from `h`; if it is `nil` then `x = w`,
otherwise its first step is an `A.Adj x _`, contradicting `hx`. -/
theorem famIsolated_reach {W : Type*} (A : SimpleGraph W) {x w : W} (hx : ∀ y, ¬ A.Adj x y)
    (h : A.Reachable x w) : x = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hx _)

-- proof of `famImageCard_isolated` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Isolated extra vertices each form their own class: if `Y ⊆ X` and every
`x ∈ X \ Y` has no `A`-neighbour, then `|X / A| = |Y / A| + |X \ Y|`.
Proof: `X = Y ∪ (X \ Y)` (disjoint), so `X.image mk = Y.image mk ∪
(X \ Y).image mk`. The two images are disjoint and `mk` is injective on
`X \ Y`: `mk x = mk w` gives `A.Reachable x w`, so `x = w` by
`famIsolated_reach` (for `w ∈ Y` this contradicts `x ∉ Y`). Conclude with
`card_union_of_disjoint` and `card_image_of_injOn`. -/
theorem famImageCard_isolated {W : Type*} [DecidableEq W] (A : SimpleGraph W) {X Y : Finset W}
    (hYX : Y ⊆ X) (hiso : ∀ x ∈ X \ Y, ∀ w, ¬ A.Adj x w) :
    (X.image A.connectedComponentMk).card =
      (Y.image A.connectedComponentMk).card + (X \ Y).card := by
  have hU : X.image A.connectedComponentMk =
      Y.image A.connectedComponentMk ∪ (X \ Y).image A.connectedComponentMk := by
    rw [← image_union, union_sdiff_of_subset hYX]
  have hdisj : Disjoint (Y.image A.connectedComponentMk)
      ((X \ Y).image A.connectedComponentMk) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc1
    obtain ⟨x, hx, hxc⟩ := mem_image.mp hc2
    have hr : A.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hxc
    have hxy : x = y := famIsolated_reach A (hiso x hx) hr
    rw [mem_sdiff] at hx
    exact hx.2 (hxy ▸ hy)
  have hinj : Set.InjOn A.connectedComponentMk ((X \ Y : Finset W) : Set W) := by
    intro x hx w _ hxw
    have hr : A.Reachable x w := SimpleGraph.ConnectedComponent.eq.mp hxw
    exact famIsolated_reach A (hiso x (Finset.mem_coe.mp hx)) hr
  rw [hU, card_union_of_disjoint hdisj, card_image_of_injOn hinj]

-- proof of `famCard_le_of_disjoint_meets` by claude-haiku (fallback, compile round 2)
/-- Pairwise disjoint sets that each meet `R` are at most `|R|` many.
Proof: choose for each `T ∈ 𝒯` an element of `T ∩ R` (`Classical.choose`);
this map `𝒯 → R` is injective on `𝒯` because distinct members are disjoint.
Apply `card_le_card_of_injOn`. -/
theorem famCard_le_of_disjoint_meets {α : Type*} [DecidableEq α] (𝒯 : Finset (Finset α))
    (R : Finset α) (hdisj : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T')
    (hmeet : ∀ T ∈ 𝒯, (T ∩ R).Nonempty) : 𝒯.card ≤ R.card := by
  classical
  rcases 𝒯.eq_empty_or_nonempty with h0 | ⟨T0, hT0⟩
  · simp [h0]
  obtain ⟨x0, _⟩ := hmeet T0 hT0
  haveI : Nonempty α := ⟨x0⟩
  have hmeet' : ∀ T ∈ 𝒯, ∃ x, x ∈ T ∩ R := hmeet
  choose! f hf using hmeet'
  apply card_le_card_of_injOn f
  · intro T hT
    exact (Finset.mem_inter.mp (hf T hT)).2
  · intro T hT T' hT' heq
    by_contra hne
    have h1 := (Finset.mem_inter.mp (hf T hT)).1
    have h2 := (Finset.mem_inter.mp (hf T' hT')).1
    rw [heq] at h1
    exact Finset.disjoint_left.mp (hdisj T hT T' hT' hne) h1 h2

-- proof of `famSum_le_one` by claude-haiku (fallback, compile round 1)
/-- A sum of terms `≤ 1`, at most one of which is nonzero, is at most `1`.
Proof: if all terms are `0`, the sum is `0` (`sum_eq_zero`). Otherwise pick
`u ∈ s` with `1 ≤ f u`; every other term is `0` by `h2`, so the sum equals
`f u ≤ 1` (`sum_eq_single`). -/
theorem famSum_le_one {α : Type*} (s : Finset α) (f : α → ℕ) (h1 : ∀ u ∈ s, f u ≤ 1)
    (h2 : ∀ u ∈ s, ∀ v ∈ s, 1 ≤ f u → 1 ≤ f v → u = v) : ∑ u ∈ s, f u ≤ 1 := by
  by_cases hex : ∃ u ∈ s, 1 ≤ f u
  · obtain ⟨u, hu, hfu⟩ := hex
    rw [Finset.sum_eq_single u]
    · exact h1 u hu
    · intro v hv hvu
      by_contra hne
      have h1v : 1 ≤ f v := by omega
      exact hvu (h2 v hv u hu h1v hfu)
    · intro hu'
      exact absurd hu hu'
  · push_neg at hex
    rw [Finset.sum_eq_zero]
    · omega
    · intro u hu
      have := hex u hu
      omega

-- proof of `famCard_le_witness` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Counting by witnesses: if each `a ∈ s` has a witness `b ∈ F` with `P a b`,
and a witness determines `a`, then `|s|` is at most the number of
`b ∈ F` witnessing some `a ∈ s`.
Proof: let `g a` be a chosen witness (`Classical.choose`). `g` maps `s` into
`F.filter _` and is injective on `s` by `huniq`; apply
`card_le_card_of_injOn`. -/
theorem famCard_le_witness {α β : Type*} (s : Finset α) (F : Finset β) (P : α → β → Prop)
    (hex : ∀ a ∈ s, ∃ b ∈ F, P a b)
    (huniq : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ F, P a b → P a' b → a = a') :
    s.card ≤ (F.filter (fun b => ∃ a ∈ s, P a b)).card := by
  rcases s.eq_empty_or_nonempty with h0 | ⟨a0, ha0⟩
  · simp [h0]
  obtain ⟨b0, _, _⟩ := hex a0 ha0
  haveI : Nonempty β := ⟨b0⟩
  choose! g hgF hgP using hex
  apply card_le_card_of_injOn g
  · intro a ha
    exact Finset.mem_filter.mpr ⟨hgF a ha, a, ha, hgP a ha⟩
  · intro a ha a' ha' heq
    have h' : P a' (g a) := by
      rw [heq]
      exact hgP a' ha'
    exact huniq a ha a' ha' (g a) (hgF a ha) (hgP a ha) h'

-- proof of `famCard_three_filters` by claude-haiku (fallback, compile round 2)
/-- Three pairwise exclusive filters of `F` have total size at most `|F|`.
Proof: the three filters are pairwise disjoint (`disjoint_filter`), so the
sum of their sizes is the size of their union (`card_union_of_disjoint`
twice), which is a subset of `F`. -/
theorem famCard_three_filters {β : Type*} (F : Finset β) (P Q R : β → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hPQ : ∀ b ∈ F, P b → ¬ Q b) (hPR : ∀ b ∈ F, P b → ¬ R b) (hQR : ∀ b ∈ F, Q b → ¬ R b) :
    (F.filter P).card + (F.filter Q).card + (F.filter R).card ≤ F.card := by
  classical
  have hPQd : Disjoint (F.filter P) (F.filter Q) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_filter] at hb1 hb2
    exact hPQ b hb1.1 hb1.2 hb2.2
  have hPRd : Disjoint (F.filter P) (F.filter R) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_filter] at hb1 hb2
    exact hPR b hb1.1 hb1.2 hb2.2
  have hQRd : Disjoint (F.filter Q) (F.filter R) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_filter] at hb1 hb2
    exact hQR b hb1.1 hb1.2 hb2.2
  have hdisjU : Disjoint (F.filter P ∪ F.filter Q) (F.filter R) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hPRd, hQRd⟩
  have hsub : F.filter P ∪ F.filter Q ∪ F.filter R ⊆ F := by
    intro b hb
    simp only [mem_union, mem_filter] at hb
    rcases hb with (h | h) | h <;> exact h.1
  calc (F.filter P).card + (F.filter Q).card + (F.filter R).card
      = (F.filter P ∪ F.filter Q).card + (F.filter R).card := by
        rw [card_union_of_disjoint hPQd]
    _ = (F.filter P ∪ F.filter Q ∪ F.filter R).card := by
        rw [card_union_of_disjoint hdisjU]
    _ ≤ F.card := card_le_card hsub

/-- Gluing a finite family of sets one at a time: if `P Y0` holds and adding
any `T ∈ O` to `Y0 ∪ ⋃ O'` (for `O' ⊆ O`, `T ∉ O'`) preserves `P`, then
`P (Y0 ∪ ⋃ O)`.
Proof: prove `∀ O' ⊆ O, P (Y0 ∪ O'.biUnion id)` by `Finset.induction_on O'`;
for `insert T O'` rewrite `(insert T O').biUnion id = T ∪ O'.biUnion id`
(`biUnion_insert`) and reassociate the union. -/
theorem famGlueInduct {α : Type*} [DecidableEq α] (Y0 : Finset α) (O : Finset (Finset α))
    (P : Finset α → Prop) (h0 : P Y0)
    (hstep : ∀ T ∈ O, ∀ O' ⊆ O, T ∉ O' →
      P (Y0 ∪ O'.biUnion id) → P (Y0 ∪ O'.biUnion id ∪ T)) :
    P (Y0 ∪ O.biUnion id) := by
  have key : ∀ O' ⊆ O, P (Y0 ∪ O'.biUnion id) := by
    intro O'
    induction O' using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert T O' hT ih =>
      intro hsub
      have hO' : O' ⊆ O := fun x hx => hsub (mem_insert_of_mem hx)
      have h := hstep T (hsub (mem_insert_self _ _)) O' hO' hT (ih hO')
      have heq : Y0 ∪ (insert T O').biUnion id = Y0 ∪ O'.biUnion id ∪ T := by
        rw [biUnion_insert]
        ext x
        simp only [mem_union, id]
        tauto
      rw [heq]
      exact h
  exact key O (subset_refl _)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : MGraph V E)

/-! ### Basic facts on `edgesIn`, `edgesBetween`, `adjGraph` and components -/

open Classical in
/-- Membership in `edgesBetween`. Proof: `simp [edgesBetween]`. -/
theorem famMem_edgesBetween {X Y : Finset V} {e : E} :
    e ∈ G.edgesBetween X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(x, y) := by
  simp [edgesBetween]

/-- `edgesIn` is monotone. Proof: `inPi_zero_mono_mem_edgesIn` on both sides. -/
theorem famEdgesIn_mono {X Y : Finset V} (h : X ⊆ Y) : G.edgesIn X ⊆ G.edgesIn Y := by
  intro e he
  rw [inPi_zero_mono_mem_edgesIn] at he ⊢
  exact fun v hv => h (he v hv)

-- proof of `famEdgesIn_disj` by claude-haiku (fallback, compile round 1)
/-- Edges inside disjoint vertex sets are different: an edge has an end
(`Sym2` is never empty, e.g. `Sym2.out_fst_mem`), which cannot lie in both.
Proof: `disjoint_left`, take an end of `e` with `inPi_zero_mono_mem_edgesIn`. -/
theorem famEdgesIn_disj {X Y : Finset V} (h : Disjoint X Y) :
    Disjoint (G.edgesIn X) (G.edgesIn Y) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [MGraph.edgesIn, mem_filter, mem_univ, true_and] at he1 he2
  have hm := Sym2.out_fst_mem (G.ends e)
  exact Finset.disjoint_left.mp h (he1 _ hm) (he2 _ hm)

/-- Adjacency in `G[X]` is monotone in `X`. Proof: unfold `adjGraph`; the
membership conditions transfer along `h`. -/
theorem famAdj_mono {X Y : Finset V} (h : X ⊆ Y) {a b : V} (hab : (G.adjGraph X).Adj a b) :
    (G.adjGraph Y).Adj a b := by
  obtain ⟨ha, hb, hne, e, he⟩ := hab
  exact ⟨h ha, h hb, hne, e, he⟩

/-- Reachability in `G[X]` is monotone in `X`.
Proof: `SimpleGraph.Reachable.mono` with `famAdj_mono`. -/
theorem famReach_mono {X Y : Finset V} (h : X ⊆ Y) {a b : V}
    (hab : (G.adjGraph X).Reachable a b) : (G.adjGraph Y).Reachable a b :=
  hab.mono (fun _ _ h' => G.famAdj_mono h h')

/-- `v ∈ X` lies in its own component. Proof: `inPi_zero_mono_mem_compVerts`
and `SimpleGraph.Reachable.refl`. -/
theorem famCompVerts_self {X : Finset V} {v : V} (hv : v ∈ X) : v ∈ G.compVerts X v := by
  rw [inPi_zero_mono_mem_compVerts]
  exact ⟨hv, SimpleGraph.Reachable.refl _⟩

/-- A component lies in `X`. Proof: `compVerts` is a filter of `X`. -/
theorem famCompVerts_sub (X : Finset V) (v : V) : G.compVerts X v ⊆ X := by
  intro w hw
  exact (G.inPi_zero_mono_mem_compVerts.mp hw).1

-- proof of `famCompVerts_eq_of_mem` by claude-haiku (fallback, compile round 1)
/-- Components are determined by any of their vertices.
Proof: `inPi_zero_mono_mem_compVerts`; `Reachable v w` gives
`Reachable w u ↔ Reachable v u` by `trans`/`symm`. -/
theorem famCompVerts_eq_of_mem {X : Finset V} {v w : V} (h : w ∈ G.compVerts X v) :
    G.compVerts X w = G.compVerts X v := by
  have hr : (G.adjGraph X).Reachable v w := by
    simp only [MGraph.compVerts, mem_filter] at h
    exact h.2
  ext u
  simp only [MGraph.compVerts, mem_filter]
  constructor
  · rintro ⟨hu, hwu⟩
    exact ⟨hu, hr.trans hwu⟩
  · rintro ⟨hu, hvu⟩
    exact ⟨hu, hr.symm.trans hvu⟩

-- proof of `famCompVerts_disj` by claude-haiku (fallback, compile round 1)
/-- Distinct components are disjoint. Proof: if `u` is in both, then by
`famCompVerts_eq_of_mem` both equal `compVerts X u`. -/
theorem famCompVerts_disj {X : Finset V} {v w : V} (h : G.compVerts X v ≠ G.compVerts X w) :
    Disjoint (G.compVerts X v) (G.compVerts X w) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  apply h
  exact (famCompVerts_eq_of_mem G hu1).symm.trans (famCompVerts_eq_of_mem G hu2)

-- proof of `famComp_conn` by claude-haiku (fallback, compile round 1)
/-- A component is connected as an induced subgraph: any two of its vertices
are joined inside `G[compVerts X v]`.
Proof: first show `w ∈ compVerts X v → (G.adjGraph (compVerts X v)).Reachable v w`
by induction on `Relation.ReflTransGen` (`SimpleGraph.reachable_iff_reflTransGen`)
of `(G.adjGraph X).Reachable v w`: along a step `c ~ d` in `G[X]` with `c`
reachable from `v`, also `d ∈ compVerts X v`, so `c ~ d` in
`G[compVerts X v]` (same edge). For `a, b` use
`famCompVerts_eq_of_mem` to replace `v` by `a`. -/
theorem famComp_conn {X : Finset V} {v a b : V} (ha : a ∈ G.compVerts X v)
    (hb : b ∈ G.compVerts X v) : (G.adjGraph (G.compVerts X v)).Reachable a b := by
  have haX : a ∈ X := famCompVerts_sub G X v ha
  have hmem : ∀ z, z ∈ G.compVerts X a ↔ z ∈ X ∧ (G.adjGraph X).Reachable a z := by
    intro z
    simp only [MGraph.compVerts, mem_filter]
  have key : ∀ (x y : V) (p : (G.adjGraph X).Walk x y), x ∈ G.compVerts X a →
      (G.adjGraph (G.compVerts X a)).Reachable x y := by
    intro x y p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons x1 z y1 hadj p ih =>
      intro hx1
      obtain ⟨_, hax1⟩ := (hmem x1).mp hx1
      have hz1 : z ∈ G.compVerts X a :=
        (hmem z).mpr ⟨(by obtain ⟨_, hzX, _⟩ := hadj; exact hzX), hax1.trans hadj.reachable⟩
      obtain ⟨hA, _, hne, e, he⟩ := hadj
      exact (show (G.adjGraph (G.compVerts X a)).Adj x1 z from ⟨hx1, hz1, hne, e, he⟩).reachable.trans
        (ih hz1)
  rw [← famCompVerts_eq_of_mem G ha]
  have hb' : b ∈ G.compVerts X a := by
    rw [famCompVerts_eq_of_mem G ha]
    exact hb
  obtain ⟨p⟩ := ((hmem b).mp hb').2
  exact key a b p (famCompVerts_self G haX)

-- proof of `famCompEdges_eq` by claude-haiku (fallback, compile round 1)
/-- The edges of a component are the edges inside its vertex set.
Proof: `ext e`; `inPi_zero_mono_mem_compEdges` and
`inPi_zero_mono_mem_edgesIn`, using `famCompVerts_sub`. -/
theorem famCompEdges_eq (X : Finset V) (v : V) :
    G.compEdges X v = G.edgesIn (G.compVerts X v) := by
  ext e
  simp only [MGraph.compEdges, MGraph.edgesIn, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨fun w hw => famCompVerts_sub G X v (h w hw), h⟩

-- proof of `famCompVerts_eq_of_closed` by claude-haiku (fallback, compile round 1)
/-- An edge-closed connected `C ⊆ X` containing `v` is the component of `v`.
Proof: `ext w`. If `w ∈ C`, `hconn` gives a path in `G[C]`, hence in `G[X]`
(`famReach_mono`), so `w ∈ compVerts X v`. If `w ∈ compVerts X v`, then
`mp_ec_reach hC` along `Reachable v w` gives `w ∈ C` from `v ∈ C`. -/
theorem famCompVerts_eq_of_closed {X C : Finset V} {v : V} (hCX : C ⊆ X) (hv : v ∈ C)
    (hC : G.EdgeClosed X C) (hconn : ∀ w ∈ C, (G.adjGraph C).Reachable v w) :
    G.compVerts X v = C := by
  ext w
  simp only [MGraph.compVerts, mem_filter]
  constructor
  · rintro ⟨_, hvw⟩
    exact (G.mp_ec_reach hC hvw).mp hv
  · intro hw
    exact ⟨hCX hw, G.famReach_mono hCX (hconn w hw)⟩

/-! ### `InPi` and excess of connected sets -/

/-- The `InPi` bound for one component, with `compEdges` rewritten.
Proof: `hX v hv` and `famCompEdges_eq`. -/
theorem famInPi_comp_bound {r : ℕ} {X : Finset V} (hX : G.InPi r X) {v : V} (hv : v ∈ X) :
    (G.edgesIn (G.compVerts X v)).card + 1 ≤ (G.compVerts X v).card + r := by
  have := hX v hv
  rwa [famCompEdges_eq] at this

-- proof of `famCompVerts_conn` by claude-haiku (fallback, compile round 1)
/-- In a connected set every component is the whole set.
Proof: `ext w`; `inPi_zero_mono_mem_compVerts` and `hconn v hv w hw`. -/
theorem famCompVerts_conn {T : Finset V}
    (hconn : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b) {v : V} (hv : v ∈ T) :
    G.compVerts T v = T := by
  ext w
  simp only [MGraph.compVerts, mem_filter]
  constructor
  · rintro ⟨hwT, _⟩
    exact hwT
  · intro hw
    exact ⟨hw, hconn v hv w hw⟩

/-- A connected set with `|E(T)| + 1 ≤ |T| + r` is in `Π_r`.
Proof: for `v ∈ T`, `famCompVerts_conn` and `famCompEdges_eq` turn the
`InPi` condition into `h`. -/
theorem famInPi_of_conn {r : ℕ} {T : Finset V}
    (hconn : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b)
    (h : (G.edgesIn T).card + 1 ≤ T.card + r) : G.InPi r T := by
  intro v hv
  rw [famCompEdges_eq, famCompVerts_conn G hconn hv]
  exact h

-- proof of `famNumComp_conn` by claude-haiku (fallback, compile round 1)
/-- A nonempty connected set has one component.
Proof: unfold `numComp`; all `connectedComponentMk w` (`w ∈ T`) equal
`connectedComponentMk v` for a fixed `v ∈ T` (`ConnectedComponent.eq`), so the
image is `{mk v}` (`card_eq_one`, or `image_const`). -/
theorem famNumComp_conn {T : Finset V} (hT : T.Nonempty)
    (hconn : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b) : G.numComp T = 1 := by
  obtain ⟨v, hv⟩ := hT
  unfold MGraph.numComp
  rw [Finset.card_eq_one]
  refine ⟨(G.adjGraph T).connectedComponentMk v, ?_⟩
  ext c
  simp only [mem_image, mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v hv w hw).symm
  · rintro rfl
    exact ⟨v, hv, rfl⟩

/-- Excess of a nonempty connected set: `ex(T) = |E(T)| - |T| + 1`.
Proof: unfold `excess`, rewrite with `famNumComp_conn`. -/
theorem famExcess_conn {T : Finset V} (hT : T.Nonempty)
    (hconn : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b) :
    G.excess T = ((G.edgesIn T).card : ℤ) - T.card + 1 := by
  unfold excess
  rw [famNumComp_conn G hT hconn]
  push_cast
  ring

/-! ### `Π_r` is closed under sub-multigraphs

A sub-multigraph is given by `H : MGraph V E'`, an injective `f : E' → E` with
`G.ends (f e) = H.ends e`, and a vertex set `Y ⊆ X`. -/

/-- Adjacency transfers to the bigger multigraph.
Proof: unfold `adjGraph`; an `H`-edge `e` with ends `s(a, b)` gives the
`G`-edge `f e` with the same ends; membership in `X` from `hYX`. -/
theorem famEmb_adj {E' : Type*} [Fintype E'] (H : MGraph V E') (f : E' → E)
    (hends : ∀ e, G.ends (f e) = H.ends e) {X Y : Finset V} (hYX : Y ⊆ X) {a b : V}
    (h : (H.adjGraph Y).Adj a b) : (G.adjGraph X).Adj a b := by
  obtain ⟨ha, hb, hne, e, he⟩ := h
  exact ⟨hYX ha, hYX hb, hne, f e, by rw [hends, he]⟩

/-- Reachability transfers to the bigger multigraph.
Proof: `SimpleGraph.Reachable.mono` with `famEmb_adj`. -/
theorem famEmb_reach {E' : Type*} [Fintype E'] (H : MGraph V E') (f : E' → E)
    (hends : ∀ e, G.ends (f e) = H.ends e) {X Y : Finset V} (hYX : Y ⊆ X) {a b : V}
    (h : (H.adjGraph Y).Reachable a b) : (G.adjGraph X).Reachable a b :=
  h.mono (fun _ _ h' => G.famEmb_adj H f hends hYX h')

/-- Components of the sub-multigraph lie in components of `G[X]`.
Proof: `inPi_zero_mono_mem_compVerts` for both graphs and `famEmb_reach`. -/
theorem famEmb_compVerts {E' : Type*} [Fintype E'] (H : MGraph V E') (f : E' → E)
    (hends : ∀ e, G.ends (f e) = H.ends e) {X Y : Finset V} (hYX : Y ⊆ X) (v : V) :
    H.compVerts Y v ⊆ G.compVerts X v := by
  intro w hw
  rw [inPi_zero_mono_mem_compVerts] at hw ⊢
  exact ⟨hYX hw.1, G.famEmb_reach H f hends hYX hw.2⟩

-- proof of `famEmb_compEdges_card` by claude-haiku (fallback, compile round 1)
open Classical in
/-- The edges of an `H`-component inject into the `G`-component edges lying
inside the `H`-component.
Proof: `card_le_card_of_injOn f`. For `e ∈ H.compEdges Y v`, its ends lie in
`H.compVerts Y v ⊆ Y ⊆ X` (`inPi_zero_mono_mem_compEdges`), so `f e` is in
`G.edgesIn X` and its ends are in `H.compVerts Y v ⊆ G.compVerts X v`
(`famEmb_compVerts`), i.e. `f e ∈ G.compEdges X v` and passes the filter.
Injectivity is `hf`. -/
theorem famEmb_compEdges_card {E' : Type*} [Fintype E'] (H : MGraph V E') (f : E' → E)
    (hf : Function.Injective f) (hends : ∀ e, G.ends (f e) = H.ends e) {X Y : Finset V}
    (hYX : Y ⊆ X) (v : V) :
    (H.compEdges Y v).card ≤
      ((G.compEdges X v).filter (fun e => ∀ w ∈ G.ends e, w ∈ H.compVerts Y v)).card := by
  apply card_le_card_of_injOn f
  · intro e he
    have he' : e ∈ H.compEdges Y v := he
    obtain ⟨hHE, hHV⟩ := (inPi_zero_mono_mem_compEdges H).mp he'
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · refine (inPi_zero_mono_mem_compEdges G).mpr ⟨(inPi_zero_mono_mem_edgesIn G).mpr ?_, ?_⟩
      · intro u hu
        rw [hends e] at hu
        exact hYX ((inPi_zero_mono_mem_compVerts H).mp (hHV u hu)).1
      · intro w hw
        rw [hends e] at hw
        exact G.famEmb_compVerts H f hends hYX v (hHV w hw)
    · intro w hw
      rw [hends e] at hw
      exact hHV w hw
  · intro e _ e' _ heq
    exact hf heq

open Classical in
/-- `Π_r` is closed under sub-multigraphs: `G[X] ∈ Π_r`, `Y ⊆ X` and `H` a
sub-multigraph give `H[Y] ∈ Π_r`.
Proof: fix `v ∈ Y`, `C = G.compVerts X v`, `W = H.compVerts Y v ⊆ C`
(nonempty, contains `v`). `inPi_zero_mono_K` gives `|C \ W| ≤` the number of
edges of `C` not inside `W`; the edges inside `W` bound `|H.compEdges Y v|`
(`famEmb_compEdges_card`); the two filters partition `G.compEdges X v`
(`card_filter_add_card_filter_not`); `hX v` bounds `|G.compEdges X v|`;
and `|C| = |W| + |C \ W|` (`card_sdiff_add_card_eq_card`). `omega`. -/
theorem famInPi_emb {E' : Type*} [Fintype E'] (H : MGraph V E') (f : E' → E)
    (hf : Function.Injective f) (hends : ∀ e, G.ends (f e) = H.ends e) {r : ℕ}
    {X Y : Finset V} (hYX : Y ⊆ X) (hX : G.InPi r X) : H.InPi r Y := by
  intro v hv
  have hvX : v ∈ X := hYX hv
  have hWC : H.compVerts Y v ⊆ G.compVerts X v := G.famEmb_compVerts H f hends hYX v
  have hWne : (H.compVerts Y v).Nonempty := ⟨v, H.famCompVerts_self hv⟩
  have hK := G.inPi_zero_mono_K X v _ (H.compVerts Y v) hWC hWne rfl
  have hE := G.famEmb_compEdges_card H f hf hends hYX v
  have hsplit := card_filter_add_card_filter_not
    (s := G.compEdges X v) (fun e => ∀ w ∈ G.ends e, w ∈ H.compVerts Y v)
  have hXv := hX v hvX
  have hsd := card_sdiff_add_card_eq_card hWC
  omega

/-- Induced subgraphs: `G[X] ∈ Π_r` and `Y ⊆ X` give `G[Y] ∈ Π_r`.
Proof: `famInPi_emb` with `H = G`, `f = id`. -/
theorem famInPi_mono {r : ℕ} {X Y : Finset V} (hX : G.InPi r X) (hYX : Y ⊆ X) :
    G.InPi r Y :=
  G.famInPi_emb G id Function.injective_id (fun _ => rfl) hYX hX

/-! ### Edge-subgraphs `⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}` and excess -/

-- proof of `famSub_edgesIn_card` by claude-haiku (fallback, compile round 1)
/-- The edges of `G_F[X]` correspond to the edges of `G[X]` lying in `F`.
Proof: unfold `edgesIn`; the map `Subtype.val` is a bijection from
`G_F.edgesIn X` onto `(G.edgesIn X).filter (· ∈ F)` (`card_bij` or
`card_map` with `Function.Embedding.subtype`, then `ext` and `simp`). -/
theorem famSub_edgesIn_card (F : Finset E) (X : Finset V) :
    ((⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).edgesIn X).card =
      ((G.edgesIn X).filter (· ∈ F)).card := by
  have hset : (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).edgesIn X =
      (G.edgesIn X).subtype (· ∈ F) := by
    ext ⟨e, he⟩
    simp only [MGraph.edgesIn, Finset.mem_subtype, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hset, Finset.card_subtype]

-- proof of `famSub_adj_eq` by claude-haiku (fallback, compile round 1)
/-- If `F` contains every edge of `G[X]`, then `G_F[X]` and `G[X]` have the same
adjacency.
Proof: `SimpleGraph.ext`, `funext`, `propext`; an adjacency `a ~ b` of `G[X]`
comes from an edge `e` with ends `s(a, b)`, `a, b ∈ X`, so
`e ∈ G.edgesIn X ⊆ F` and `⟨e, _⟩` witnesses it in `G_F`; the converse uses
`e.1`. -/
theorem famSub_adj_eq (F : Finset E) (X : Finset V) (h : G.edgesIn X ⊆ F) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).adjGraph X = G.adjGraph X := by
  ext a b
  constructor
  · rintro ⟨ha, hb, hne, e, he⟩
    exact ⟨ha, hb, hne, e.1, he⟩
  · rintro ⟨ha, hb, hne, e, he⟩
    have heX : e ∈ G.edgesIn X := by
      rw [inPi_zero_mono_mem_edgesIn]
      intro u hu
      rw [he, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ha
      · exact hb
    exact ⟨ha, hb, hne, ⟨e, h heX⟩, he⟩

-- proof of `famSub_excess_eq` by claude-haiku (fallback, compile round 1)
/-- If `F` contains every edge of `G[X]`, then `G_F[X]` and `G[X]` have the same
excess.
Proof: unfold `excess` and `numComp`; rewrite with `famSub_adj_eq`, and use
`famSub_edgesIn_card` with `filter_true_of_mem` (all edges are in `F`). -/
theorem famSub_excess_eq (F : Finset E) (X : Finset V) (h : G.edgesIn X ⊆ F) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).excess X = G.excess X := by
  unfold MGraph.excess MGraph.numComp
  rw [G.famSub_adj_eq F X h, G.famSub_edgesIn_card F X,
    Finset.filter_true_of_mem (fun e he => h he)]

-- proof of `famSub_inPi` by claude-haiku (fallback, compile round 1)
/-- If `F` contains every edge of `G[X]` and `G_F[X] ∈ Π_r`, then `G[X] ∈ Π_r`.
Proof: `compVerts` agree (unfold, rewrite with `famSub_adj_eq`). For the edges
use `famCompEdges_eq` on both graphs: `G_F.edgesIn C` maps bijectively onto
`G.edgesIn C` for `C ⊆ X` (`famSub_edgesIn_card`, all edges of `G[C]` are in
`G.edgesIn X ⊆ F` by `famEdgesIn_mono`). -/
theorem famSub_inPi (F : Finset E) (X : Finset V) (h : G.edgesIn X ⊆ F) {r : ℕ}
    (hH : (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).InPi r X) : G.InPi r X := by
  intro v hv
  have hH' := hH v hv
  have hV : (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).compVerts X v = G.compVerts X v := by
    unfold MGraph.compVerts
    rw [G.famSub_adj_eq F X h]
  have hEH : (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).compEdges X v =
      (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).edgesIn
        ((⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).compVerts X v) := by
    ext e
    constructor
    · intro he
      have he' := (inPi_zero_mono_mem_compEdges _).mp he
      exact (inPi_zero_mono_mem_edgesIn _).mpr he'.2
    · intro he
      have he' := (inPi_zero_mono_mem_edgesIn _).mp he
      exact (inPi_zero_mono_mem_compEdges _).mpr
        ⟨(inPi_zero_mono_mem_edgesIn _).mpr (fun u hu => famCompVerts_sub _ X v (he' u hu)), he'⟩
  have hC : ((⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).compEdges X v).card =
      (G.compEdges X v).card := by
    rw [hEH, G.famCompEdges_eq X v, hV, G.famSub_edgesIn_card F (G.compVerts X v),
      Finset.filter_true_of_mem (fun e he => h (G.famEdgesIn_mono (G.famCompVerts_sub X v) he))]
  rw [hV, hC] at hH'
  exact hH'

/-- The excess of `G_F[X]` depends only on the finset `F`.
Proof: `subst h; rfl`. -/
theorem famSub_excess_congr {F₁ F₂ : Finset E} (h : F₁ = F₂) (X : Finset V) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F₁}).excess X =
      (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F₂}).excess X := by
  subst h
  rfl

-- proof of `famFilter_insert_card` by claude-haiku (fallback, compile round 1)
/-- Counting the edges of `G[X]` in `insert e F` (`e ∉ F`).
Proof: `filter_insert`-style: `(G.edgesIn X).filter (· ∈ insert e F)` is
`insert e` of the `F`-filter when `e ∈ G.edgesIn X` and equals it otherwise
(`mem_insert`); in the first case `e` is not in the `F`-filter
(`card_insert_of_notMem`). -/
theorem famFilter_insert_card (F : Finset E) (X : Finset V) {e : E} (heF : e ∉ F) :
    ((G.edgesIn X).filter (· ∈ insert e F)).card =
      ((G.edgesIn X).filter (· ∈ F)).card + if e ∈ G.edgesIn X then 1 else 0 := by
  by_cases he : e ∈ G.edgesIn X
  · have hset : (G.edgesIn X).filter (· ∈ insert e F) =
        insert e ((G.edgesIn X).filter (· ∈ F)) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, h⟩
        rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, h⟩
      · rintro (rfl | ⟨hx, h⟩)
        · exact ⟨he, Or.inl rfl⟩
        · exact ⟨hx, Or.inr h⟩
    have hnot : e ∉ (G.edgesIn X).filter (· ∈ F) := fun h => heF (mem_filter.mp h).2
    rw [hset, card_insert_of_notMem hnot, if_pos he]
  · have hset : (G.edgesIn X).filter (· ∈ insert e F) = (G.edgesIn X).filter (· ∈ F) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, h⟩
        rcases h with rfl | h
        · exact absurd hx he
        · exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        exact ⟨hx, Or.inr h⟩
    rw [hset, if_neg he, add_zero]

-- proof of `famSub_numComp_insert_out` by claude-haiku (fallback, compile round 1)
/-- An edge `e` outside `G[X]` does not change the adjacency of `G_F[X]`, so
`G_F[X]` and `G_{insert e F}[X]` have the same number of components.
Proof: the two `adjGraph X` are equal (`SimpleGraph.ext`): a witness edge with
ends `s(a, b)`, `a, b ∈ X` lies in `G.edgesIn X`, so it is not `e` and lies
in `F`. Then unfold `numComp` and rewrite. -/
theorem famSub_numComp_insert_out (F : Finset E) (X : Finset V) {e : E}
    (he : e ∉ G.edgesIn X) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).numComp X =
      (⟨fun e => G.ends e.1⟩ : MGraph V {e' // e' ∈ insert e F}).numComp X := by
  have hadj : (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).adjGraph X =
      (⟨fun e => G.ends e.1⟩ : MGraph V {e' // e' ∈ insert e F}).adjGraph X := by
    ext a b
    constructor
    · rintro ⟨ha, hb, hne, f, hf⟩
      exact ⟨ha, hb, hne, ⟨f.1, Finset.mem_insert_of_mem f.2⟩, hf⟩
    · rintro ⟨ha, hb, hne, f, hf⟩
      have hfe : f.1 ≠ e := by
        intro h
        apply he
        have hf' : G.ends e = s(a, b) := by
          rw [← h]
          exact hf
        rw [inPi_zero_mono_mem_edgesIn, hf']
        intro u hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact ha
        · exact hb
      have hfF : f.1 ∈ F := (Finset.mem_insert.mp f.2).resolve_left hfe
      exact ⟨ha, hb, hne, ⟨f.1, hfF⟩, hf⟩
  unfold MGraph.numComp
  rw [hadj]

-- proof of `famSub_numComp_insert_in` by claude-haiku (fallback, compile round 2)
/-- An edge `e` of `G[X]` merges at most two components.
Proof: write `G.ends e = s(u, v)` (`Sym2.ind` / `Sym2.exists`), `u ∈ X` from
`he`. Unfold `numComp` and apply `famNumComp_addEdge` with
`A = G_F.adjGraph X`, `B = G_{insert e F}.adjGraph X`: a `B`-adjacency
`a ~ b` comes from an edge `e'` of `insert e F`; if `e' ∈ F` it is an
`A`-adjacency, otherwise `e' = e` and `s(a, b) = s(u, v)`. -/
theorem famSub_numComp_insert_in (F : Finset E) (X : Finset V) {e : E}
    (he : e ∈ G.edgesIn X) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).numComp X ≤
      (⟨fun e => G.ends e.1⟩ : MGraph V {e' // e' ∈ insert e F}).numComp X + 1 := by
  obtain ⟨u, v, hs⟩ : ∃ u v, G.ends e = s(u, v) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) (G.ends e)
  have hu : u ∈ X := (inPi_zero_mono_mem_edgesIn G).mp he u (by rw [hs]; exact Sym2.mem_mk_left u v)
  have hB : ∀ x y, ((⟨fun e => G.ends e.1⟩ : MGraph V {e' // e' ∈ insert e F}).adjGraph X).Adj x y →
      ((⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).adjGraph X).Adj x y ∨ s(x, y) = s(u, v) := by
    intro x y hxy
    obtain ⟨hx, hy, hne, f, hf⟩ := hxy
    by_cases hfe : f.1 = e
    · right
      have h1 : G.ends e = s(x, y) := by
        rw [← hfe]
        exact hf
      rw [← h1]
      exact hs
    · left
      exact ⟨hx, hy, hne, ⟨f.1, (Finset.mem_insert.mp f.2).resolve_left hfe⟩, hf⟩
  unfold MGraph.numComp
  exact famNumComp_addEdge _ _ X hu hB

/-- Adding an edge does not decrease the excess.
Proof: unfold `excess`; rewrite edge counts with `famSub_edgesIn_card` and
`famFilter_insert_card`; split on `e ∈ G.edgesIn X` and use
`famSub_numComp_insert_in` / `famSub_numComp_insert_out`; `push_cast; omega`. -/
theorem famSub_excess_insert (F : Finset E) (X : Finset V) {e : E} (heF : e ∉ F) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).excess X ≤
      (⟨fun e => G.ends e.1⟩ : MGraph V {e' // e' ∈ insert e F}).excess X := by
  have hc := G.famFilter_insert_card F X heF
  have h1 := G.famSub_edgesIn_card F X
  have h2 := G.famSub_edgesIn_card (insert e F) X
  unfold excess
  rw [h1, h2, hc]
  by_cases he : e ∈ G.edgesIn X
  · have := G.famSub_numComp_insert_in F X he
    simp only [he, ite_true]
    push_cast
    omega
  · have := G.famSub_numComp_insert_out F X (e := e) he
    simp only [he, ite_false]
    push_cast
    omega

/-- Adding a finset `D` of edges does not decrease the excess.
Proof: `Finset.induction_on D`. For `insert a D`: `F ∪ insert a D =
insert a (F ∪ D)` (`union_insert`); if `a ∈ F ∪ D` this is `F ∪ D`
(`insert_eq_of_mem`, use `famSub_excess_congr`), otherwise apply
`famSub_excess_insert`. -/
theorem famSub_excess_union (F D : Finset E) (X : Finset V) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).excess X ≤
      (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F ∪ D}).excess X := by
  induction D using Finset.induction_on with
  | empty => rw [G.famSub_excess_congr (union_empty F) X]
  | insert a D _ ih =>
    rw [G.famSub_excess_congr (union_insert a F D) X]
    by_cases ha : a ∈ F ∪ D
    · rw [G.famSub_excess_congr (insert_eq_of_mem ha) X]
      exact ih
    · exact ih.trans (G.famSub_excess_insert (F ∪ D) X ha)

/-- Deleting edges does not increase the excess: `ex(G_F[X]) ≤ ex(G[X])`.
Proof: `famSub_excess_union F univ`, `F ∪ univ = univ`
(`famSub_excess_congr`), and `famSub_excess_eq` with `F = univ`. -/
theorem famSub_excess_le (F : Finset E) (X : Finset V) :
    (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ F}).excess X ≤ G.excess X := by
  have h1 := G.famSub_excess_union F univ X
  rw [G.famSub_excess_congr (Finset.union_eq_right.mpr (subset_univ F)) X,
    G.famSub_excess_eq univ X (subset_univ _)] at h1
  exact h1

-- proof of `famIso_adj_eq` by claude-haiku (fallback, compile round 1)
/-- If every edge of `G[X]` lies inside `Y ⊆ X`, then `G[X]` and `G[Y]` have the
same adjacency.
Proof: `SimpleGraph.ext`; an adjacency `a ~ b` of `G[X]` has a witness edge
in `G.edgesIn X`, whose ends `a, b` are then in `Y`; the converse is
`famAdj_mono`. -/
theorem famIso_adj_eq {X Y : Finset V} (hYX : Y ⊆ X)
    (hiso : ∀ e ∈ G.edgesIn X, ∀ w ∈ G.ends e, w ∈ Y) : G.adjGraph X = G.adjGraph Y := by
  ext a b
  constructor
  · rintro ⟨ha, hb, hne, e, he⟩
    have haE : a ∈ G.ends e := by
      rw [he]
      exact Sym2.mem_mk_left a b
    have hbE : b ∈ G.ends e := by
      rw [he]
      exact Sym2.mem_mk_right a b
    have heX : e ∈ G.edgesIn X := by
      rw [inPi_zero_mono_mem_edgesIn]
      intro u hu
      rw [he, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ha
      · exact hb
    exact ⟨hiso e heX a haE, hiso e heX b hbE, hne, e, he⟩
  · intro h
    exact G.famAdj_mono hYX h

-- proof of `famIso_excess_eq` by claude-haiku (fallback, compile round 1)
/-- If every edge of `G[X]` lies inside `Y ⊆ X`, then `ex(G[X]) = ex(G[Y])`:
the vertices of `X \ Y` are isolated.
Proof: `G.edgesIn X = G.edgesIn Y` (`famEdgesIn_mono` and `hiso`). Unfold
`excess`, `numComp`; rewrite `G.adjGraph X` to `G.adjGraph Y`
(`famIso_adj_eq`) and apply `famImageCard_isolated` (a vertex of `X \ Y` is
not in `Y`, so it has no neighbour in `G[Y]`); `card_sdiff_add_card_eq_card`.
-/
theorem famIso_excess_eq {X Y : Finset V} (hYX : Y ⊆ X)
    (hiso : ∀ e ∈ G.edgesIn X, ∀ w ∈ G.ends e, w ∈ Y) : G.excess X = G.excess Y := by
  have hE : G.edgesIn X = G.edgesIn Y := by
    ext e
    constructor
    · intro h
      exact (inPi_zero_mono_mem_edgesIn G).mpr (hiso e h)
    · intro h
      exact G.famEdgesIn_mono hYX h
  have hN : G.numComp X = G.numComp Y + (X \ Y).card := by
    unfold MGraph.numComp
    rw [famIso_adj_eq G hYX hiso]
    refine famImageCard_isolated (G.adjGraph Y) hYX ?_
    intro x hx w hadj
    obtain ⟨h1, _⟩ := hadj
    exact (Finset.mem_sdiff.mp hx).2 h1
  unfold MGraph.excess
  rw [hE, hN, ← card_sdiff_add_card_eq_card hYX]
  push_cast
  ring

/-- Excess is monotone for induced subgraphs: `Y ⊆ X → ex(G[Y]) ≤ ex(G[X])`.
Proof: with `F = G.edgesIn Y`: `ex(G[Y]) = ex(G_F[Y])` (`famSub_excess_eq`)
`= ex(G_F[X])` (`famIso_excess_eq` for `G_F`: every `G_F`-edge has its ends
in `Y`) `≤ ex(G[X])` (`famSub_excess_le`). -/
theorem famExcess_mono {X Y : Finset V} (hYX : Y ⊆ X) : G.excess Y ≤ G.excess X := by
  have h1 := G.famSub_excess_eq (G.edgesIn Y) Y (subset_refl _)
  have h2 := (⟨fun e => G.ends e.1⟩ : MGraph V {e // e ∈ G.edgesIn Y}).famIso_excess_eq hYX
    (by
      intro e _ w hw
      exact (G.inPi_zero_mono_mem_edgesIn.mp e.2) w hw)
  have h3 := G.famSub_excess_le (G.edgesIn Y) X
  rw [← h1, ← h2]
  exact h3

/-! ### Counting over components -/

-- proof of `famComps_cover` by claude-haiku (fallback, compile round 1)
/-- `X` is the union of its components. Proof: `ext v`; `v ∈ compVerts X v`
(`famCompVerts_self`) and `famCompVerts_sub`. -/
theorem famComps_cover (X : Finset V) : X = (X.image (G.compVerts X)).biUnion id := by
  ext x
  rw [mem_biUnion]
  constructor
  · intro hx
    exact ⟨G.compVerts X x, mem_image_of_mem (G.compVerts X) hx, G.famCompVerts_self hx⟩
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨b, _, rfl⟩ := mem_image.mp hs
    exact G.famCompVerts_sub X b hxs

-- proof of `famComps_disj` by claude-haiku (fallback, compile round 1)
/-- Distinct components are disjoint (in the form used by `card_biUnion`).
Proof: `mem_image`, then `famCompVerts_disj`. -/
theorem famComps_disj (X : Finset V) :
    ∀ C ∈ X.image (G.compVerts X), ∀ C' ∈ X.image (G.compVerts X), C ≠ C' → Disjoint C C' := by
  intro C hC C' hC' hne
  obtain ⟨b, _, rfl⟩ := mem_image.mp hC
  obtain ⟨b', _, rfl⟩ := mem_image.mp hC'
  exact G.famCompVerts_disj hne

-- proof of `famSum_card_comps` by claude-haiku (fallback, compile round 2)
/-- `|X| = Σ_C |C|` over the components.
Proof: `famComps_cover`, `card_biUnion` with `famComps_disj`. -/
theorem famSum_card_comps (X : Finset V) :
    X.card = ∑ C ∈ X.image (G.compVerts X), C.card := by
  have hd : ∀ C ∈ X.image (G.compVerts X), ∀ C' ∈ X.image (G.compVerts X), C ≠ C' →
      Disjoint (id C) (id C') := G.famComps_disj X
  have h1 : X.card = ((X.image (G.compVerts X)).biUnion id).card :=
    congrArg Finset.card (G.famComps_cover X)
  rw [h1, card_biUnion hd]
  rfl

-- proof of `famSum_edges_comps` by claude-haiku (fallback, compile round 1)
/-- `|E(X)| = Σ_C |E(C)|` over the components.
Proof: `G.edgesIn X = (X.image (compVerts X)).biUnion G.edgesIn`: an edge of
`G[X]` with an end `w` lies in `G.edgesIn (compVerts X w)` (edge-closedness:
`mp_ec_compVerts`), and `famEdgesIn_mono` with `famCompVerts_sub` gives `⊇`.
The union is disjoint by `famComps_disj` and `famEdgesIn_disj`;
`card_biUnion`. -/
theorem famSum_edges_comps (X : Finset V) :
    (G.edgesIn X).card = ∑ C ∈ X.image (G.compVerts X), (G.edgesIn C).card := by
  have hcov : G.edgesIn X = (X.image (G.compVerts X)).biUnion (fun C => G.edgesIn C) := by
    ext e
    rw [mem_biUnion]
    constructor
    · intro he
      have hm := Sym2.out_fst_mem (G.ends e)
      have hu : (G.ends e).out.1 ∈ X := (inPi_zero_mono_mem_edgesIn G).mp he _ hm
      refine ⟨G.compVerts X ((G.ends e).out.1), mem_image_of_mem _ hu, ?_⟩
      rw [inPi_zero_mono_mem_edgesIn]
      intro w hw
      exact (G.mp_ec_compVerts X _ e he _ hm w hw).mp (G.famCompVerts_self hu)
    · rintro ⟨C, hC, heC⟩
      obtain ⟨b, _, rfl⟩ := mem_image.mp hC
      rw [inPi_zero_mono_mem_edgesIn] at heC
      rw [inPi_zero_mono_mem_edgesIn]
      intro w hw
      exact G.famCompVerts_sub X b (heC w hw)
  have hd : ∀ C ∈ X.image (G.compVerts X), ∀ C' ∈ X.image (G.compVerts X), C ≠ C' →
      Disjoint (G.edgesIn C) (G.edgesIn C') := by
    intro C hC C' hC' hne
    obtain ⟨b, _, rfl⟩ := mem_image.mp hC
    obtain ⟨b', _, rfl⟩ := mem_image.mp hC'
    exact G.famEdgesIn_disj (G.famCompVerts_disj hne)
  rw [hcov, card_biUnion hd]

-- proof of `famSum_meet_comps` by claude-haiku (fallback, compile round 1)
/-- `|M| = Σ_C |C ∩ M|` over the components, for `M ⊆ X`.
Proof: `M = (X.image (compVerts X)).biUnion (· ∩ M)` (by `famComps_cover`),
disjoint by `famComps_disj`; `card_biUnion`. -/
theorem famSum_meet_comps {X M : Finset V} (hMX : M ⊆ X) :
    M.card = ∑ C ∈ X.image (G.compVerts X), (C ∩ M).card := by
  have hcov : M = (X.image (G.compVerts X)).biUnion (fun C => C ∩ M) := by
    ext x
    rw [mem_biUnion]
    constructor
    · intro hx
      refine ⟨G.compVerts X x, mem_image_of_mem _ (hMX hx), ?_⟩
      exact mem_inter.mpr ⟨G.famCompVerts_self (hMX hx), hx⟩
    · rintro ⟨C, _, hxC⟩
      exact (mem_inter.mp hxC).2
  have hd : ∀ C ∈ X.image (G.compVerts X), ∀ C' ∈ X.image (G.compVerts X), C ≠ C' →
      Disjoint (C ∩ M) (C' ∩ M) := by
    intro C hC C' hC' hne
    exact (G.famComps_disj X C hC C' hC' hne).mono inter_subset_left inter_subset_left
  calc M.card = ((X.image (G.compVerts X)).biUnion (fun C => C ∩ M)).card :=
        congrArg Finset.card hcov
    _ = ∑ C ∈ X.image (G.compVerts X), (C ∩ M).card := card_biUnion hd

-- proof of `famComp_term` by claude-haiku (fallback, compile round 1)
/-- The per-component term: if `G[X] ∈ Π_r` (`r ≥ 1`) and `M` meets every
component, then `|E(C)| + |C ∩ M| ≤ |C| + r |C ∩ M|` for a component `C`.
Proof: `C = compVerts X v`; `famInPi_comp_bound` gives `|E(C)| + 1 ≤ |C| + r`;
`hM v` gives `w ∈ M` reachable from `v`, so `w ∈ C ∩ M` and `1 ≤ |C ∩ M|`.
Then `(r - 1)(|C ∩ M| - 1) ≥ 0` (`nlinarith`). -/
theorem famComp_term {r : ℕ} (hr : 1 ≤ r) {X M : Finset V} (hX : G.InPi r X)
    (hMX : M ⊆ X) (hM : G.MeetsAllComps X M) {C : Finset V} (hC : C ∈ X.image (G.compVerts X)) :
    (G.edgesIn C).card + (C ∩ M).card ≤ C.card + r * (C ∩ M).card := by
  obtain ⟨v, hvX, rfl⟩ := mem_image.mp hC
  have h1 := G.famInPi_comp_bound hX hvX
  obtain ⟨w, hwM, hreach⟩ := hM v hvX
  have hwC : w ∈ G.compVerts X v := (inPi_zero_mono_mem_compVerts G).mpr ⟨hMX hwM, hreach⟩
  have hk : 0 < ((G.compVerts X v) ∩ M).card :=
    Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨hwC, hwM⟩⟩
  nlinarith

/-- Edge bound in `Π_r` (`r ≥ 1`) with a set `M` meeting every component:
`|E(X)| + |M| ≤ |X| + r |M|` (i.e. `|E(X)| ≤ |X| + (r - 1)|M|`).
Proof: rewrite with `famSum_edges_comps`, `famSum_meet_comps`,
`famSum_card_comps`, combine sums (`sum_add_distrib`, `mul_sum`) and apply
`sum_le_sum` with `famComp_term`. -/
theorem famEdges_le_of_meets {r : ℕ} (hr : 1 ≤ r) {X M : Finset V} (hX : G.InPi r X)
    (hMX : M ⊆ X) (hM : G.MeetsAllComps X M) :
    (G.edgesIn X).card + M.card ≤ X.card + r * M.card := by
  rw [G.famSum_edges_comps X, G.famSum_meet_comps hMX, G.famSum_card_comps X, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum (fun C hC => G.famComp_term hr hX hMX hM hC)

/-! ### Gluing a set `T` to `Y` along at most one edge

The *crossing* edges of `Y` and `T` are
`G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)`. -/

-- proof of `famEdgesIn_union_sub` by claude-haiku (fallback, compile round 1)
/-- For `C ⊆ Y` and `Y ∩ T = ∅`, an edge inside `C ∪ T` is inside `C`, inside
`T`, or crossing for `Y, T`.
Proof: `inPi_zero_mono_mem_edgesIn`; if the edge is in `G.edgesIn Y` but has
all ends in `C ∪ T`, its ends avoid `T` (disjointness) so are in `C`. -/
theorem famEdgesIn_union_sub {Y T C : Finset V} (hCY : C ⊆ Y) (hdisj : Disjoint Y T) :
    G.edgesIn (C ∪ T) ⊆
      G.edgesIn C ∪ G.edgesIn T ∪ (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)) := by
  intro e he
  rw [inPi_zero_mono_mem_edgesIn] at he
  by_cases hYe : ∀ u ∈ G.ends e, u ∈ Y
  · have hCe : e ∈ G.edgesIn C := by
      rw [inPi_zero_mono_mem_edgesIn]
      intro u hu
      rcases Finset.mem_union.mp (he u hu) with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.mp hdisj (hYe u hu))
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hCe)
  · by_cases hT2 : ∀ w ∈ G.ends e, w ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((inPi_zero_mono_mem_edgesIn G).mpr hT2))
    · apply Finset.mem_union_right
      rw [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · rw [inPi_zero_mono_mem_edgesIn]
        intro u hu
        rcases Finset.mem_union.mp (he u hu) with h | h
        · exact Finset.mem_union_left _ (hCY h)
        · exact Finset.mem_union_right _ h
      · intro hn
        rcases Finset.mem_union.mp hn with h | h
        · exact hYe ((inPi_zero_mono_mem_edgesIn G).mp h)
        · exact hT2 ((inPi_zero_mono_mem_edgesIn G).mp h)

-- proof of `famCrossing_ends` by claude-haiku (fallback, compile round 1)
/-- A crossing edge has one end in `Y` and one in `T`.
Proof: write `G.ends e = s(a, b)` (`Sym2.ind`); both ends are in `Y ∪ T`; not
both in `Y` and not both in `T`; so (after possibly swapping, `Sym2.eq_swap`)
`a ∈ Y`, `b ∈ T`. -/
theorem famCrossing_ends {Y T : Finset V} (hdisj : Disjoint Y T) {e : E}
    (he : e ∈ G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)) :
    ∃ y ∈ Y, ∃ t ∈ T, G.ends e = s(y, t) := by
  rw [mem_sdiff, mem_union, not_or] at he
  obtain ⟨hin, hB, hC⟩ := he
  have hmem : ∀ w ∈ G.ends e, w ∈ Y ∪ T := G.inPi_zero_mono_mem_edgesIn.mp hin
  obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) :=
    Sym2.ind (f := fun s => ∃ a b, s = s(a, b)) (fun x y => ⟨x, y, rfl⟩) (G.ends e)
  have ha : a ∈ Y ∪ T := hmem a (by rw [hab]; exact Sym2.mem_mk_left a b)
  have hb : b ∈ Y ∪ T := hmem b (by rw [hab]; exact Sym2.mem_mk_right a b)
  have hedge : ∀ X : Finset V, a ∈ X → b ∈ X → e ∈ G.edgesIn X := fun X h1 h2 =>
    G.inPi_zero_mono_mem_edgesIn.mpr fun w hw => by
      rw [hab] at hw
      rcases Sym2.mem_iff.mp hw with h | h <;> (rw [h]; assumption)
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact absurd (hedge Y ha hb) hB
  · exact ⟨a, ha, b, hb, hab⟩
  · exact ⟨b, hb, a, ha, by rw [hab, Sym2.eq_swap]⟩
  · exact absurd (hedge T ha hb) hC

theorem famCompVerts_union_left_adj {X : Finset V} {e : E} (he : e ∈ G.edgesIn X) {u w : V}
    (hu : u ∈ G.ends e) (hw : w ∈ G.ends e) (huw : u ≠ w) : (G.adjGraph X).Adj u w := by
  obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) :=
    Sym2.ind (f := fun s => ∃ a b, s = s(a, b)) (fun x y => ⟨x, y, rfl⟩) (G.ends e)
  have hmem : ∀ x ∈ G.ends e, x ∈ X := fun x hx => G.inPi_zero_mono_mem_edgesIn.mp he x hx
  have hs : G.ends e = s(u, w) := by
    have hu' : u = a ∨ u = b := Sym2.mem_iff.mp (by rw [← hab]; exact hu)
    have hw' : w = a ∨ w = b := Sym2.mem_iff.mp (by rw [← hab]; exact hw)
    rcases hu' with h1 | h1 <;> rcases hw' with h2 | h2
    · exact absurd (h1.trans h2.symm) huw
    · rw [hab, h1, h2]
    · rw [hab, h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) huw
  exact ⟨hmem u hu, hmem w hw, huw, e, hs⟩

theorem famCompVerts_union_left_mem {X : Finset V} {v u w : V} {e : E} (he : e ∈ G.edgesIn X)
    (hu : u ∈ G.ends e) (hw : w ∈ G.ends e) (hcu : u ∈ G.compVerts X v) :
    w ∈ G.compVerts X v := by
  by_cases huw : u = w
  · rw [← huw]; exact hcu
  · rw [inPi_zero_mono_mem_compVerts] at hcu ⊢
    exact ⟨G.inPi_zero_mono_mem_edgesIn.mp he w hw,
      hcu.2.trans (G.famCompVerts_union_left_adj he hu hw huw).reachable⟩

-- proof of `famCompVerts_union_left` by claude-haiku (fallback, compile round 1)
/-- Without crossing edges, the component of `v ∈ Y` in `G[Y ∪ T]` is its
component in `G[Y]`.
Proof: `famCompVerts_eq_of_closed` with `C = G.compVerts Y v`:
`C ⊆ Y ∪ T`; edge-closed in `Y ∪ T` since an edge of `G[Y ∪ T]` is in
`G.edgesIn Y` (use `mp_ec_compVerts`) or in `G.edgesIn T` (no end in
`Y ⊇ C`); connected by `famComp_conn`. -/
theorem famCompVerts_union_left {Y T : Finset V} (hdisj : Disjoint Y T)
    (hcross : G.edgesIn (Y ∪ T) ⊆ G.edgesIn Y ∪ G.edgesIn T) {v : V} (hv : v ∈ Y) :
    G.compVerts (Y ∪ T) v = G.compVerts Y v := by
  have hCX : G.compVerts Y v ⊆ Y ∪ T := fun w hw => mem_union_left _ (G.famCompVerts_sub Y v hw)
  have hvC : v ∈ G.compVerts Y v := G.famCompVerts_self hv
  have hEC : G.EdgeClosed (Y ∪ T) (G.compVerts Y v) := by
    intro e he u hu w hw
    rcases mem_union.mp (hcross he) with hY | hT
    · constructor
      · intro h; exact G.famCompVerts_union_left_mem hY hu hw h
      · intro h; exact G.famCompVerts_union_left_mem hY hw hu h
    · have hu' : u ∈ T := (G.inPi_zero_mono_mem_edgesIn.mp hT) u hu
      have hw' : w ∈ T := (G.inPi_zero_mono_mem_edgesIn.mp hT) w hw
      constructor
      · intro h; exact absurd (G.famCompVerts_sub Y v h) (disjoint_right.mp hdisj hu')
      · intro h; exact absurd (G.famCompVerts_sub Y v h) (disjoint_right.mp hdisj hw')
  exact G.famCompVerts_eq_of_closed hCX hvC hEC (fun w hw => G.famComp_conn hvC hw)

/-- Gluing without crossing edges keeps `Π_r`.
Proof: for `v ∈ Y`, `famCompVerts_union_left` and `famCompEdges_eq` reduce the
condition to `hY v`; for `v ∈ T` the same with `Y`, `T` swapped
(`union_comm`). -/
theorem famInPi_glue0 {r : ℕ} {Y T : Finset V} (hdisj : Disjoint Y T)
    (hcross : G.edgesIn (Y ∪ T) ⊆ G.edgesIn Y ∪ G.edgesIn T) (hY : G.InPi r Y)
    (hT : G.InPi r T) : G.InPi r (Y ∪ T) := by
  intro v hv
  rw [famCompEdges_eq]
  rcases mem_union.mp hv with hvY | hvT
  · rw [G.famCompVerts_union_left hdisj hcross hvY, ← famCompEdges_eq]
    exact hY v hvY
  · have hcross' : G.edgesIn (T ∪ Y) ⊆ G.edgesIn T ∪ G.edgesIn Y := by
      rw [union_comm T Y, union_comm (G.edgesIn T)]
      exact hcross
    rw [union_comm Y T, G.famCompVerts_union_left hdisj.symm hcross' hvT, ← famCompEdges_eq]
    exact hT v hvT

-- proof of `famGlue1_conn` by claude-haiku (fallback, compile round 2)
/-- With one crossing edge `e0 = y0 t0`, `C* = compVerts Y y0 ∪ T` is connected
(for `T` connected).
Proof: every vertex of `C*` reaches `y0` in `G[C*]`: vertices of
`compVerts Y y0` by `famComp_conn` and `famReach_mono`; vertices of `T` reach
`t0` in `G[T]` (`hconnT`, `famReach_mono`), and `t0 ~ y0` in `G[C*]` via `e0`
(`y0 ≠ t0` by disjointness). Then `trans`/`symm`. -/
theorem famGlue1_conn {Y T : Finset V} (hdisj : Disjoint Y T)
    (hconnT : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b) {e0 : E} {y0 t0 : V}
    (hy0 : y0 ∈ Y) (ht0 : t0 ∈ T) (he0 : G.ends e0 = s(y0, t0)) :
    ∀ a ∈ G.compVerts Y y0 ∪ T, ∀ b ∈ G.compVerts Y y0 ∪ T,
      (G.adjGraph (G.compVerts Y y0 ∪ T)).Reachable a b := by
  have hy0C : y0 ∈ G.compVerts Y y0 := G.famCompVerts_self hy0
  have hne : t0 ≠ y0 := fun h => Finset.disjoint_left.mp hdisj hy0 (by rw [← h]; exact ht0)
  have hadj : (G.adjGraph (G.compVerts Y y0 ∪ T)).Adj t0 y0 :=
    ⟨mem_union_right _ ht0, mem_union_left _ hy0C, hne, e0, by rw [he0, Sym2.eq_swap]⟩
  have hT0y0 : (G.adjGraph (G.compVerts Y y0 ∪ T)).Reachable t0 y0 := hadj.reachable
  have key : ∀ x ∈ G.compVerts Y y0 ∪ T,
      (G.adjGraph (G.compVerts Y y0 ∪ T)).Reachable x y0 := by
    intro x hx
    rcases mem_union.mp hx with hxC | hxT
    · exact (G.famReach_mono (fun z hz => mem_union_left _ hz) (G.famComp_conn hy0C hxC)).symm
    · exact (G.famReach_mono (fun z hz => mem_union_right _ hz) (hconnT x hxT t0 ht0)).trans hT0y0
  intro a ha b hb
  exact (key a ha).trans (key b hb).symm

-- proof of `famGlue1_closed` by claude-haiku (fallback, compile round 1)
/-- With only the crossing edge `e0 = y0 t0`, `C* = compVerts Y y0 ∪ T` is
edge-closed in `G[Y ∪ T]`.
Proof: an edge of `G[Y ∪ T]` is in `G.edgesIn Y` (closedness of
`compVerts Y y0`, `mp_ec_compVerts`; neither end in `T`), in `G.edgesIn T`
(both ends in `C*`), or is `e0` (both ends in `C*`). -/
theorem famGlue1_closed {Y T : Finset V} (hdisj : Disjoint Y T) {e0 : E} {y0 t0 : V}
    (hy0 : y0 ∈ Y) (ht0 : t0 ∈ T) (he0 : G.ends e0 = s(y0, t0))
    (hcross : G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T) ⊆ {e0}) :
    G.EdgeClosed (Y ∪ T) (G.compVerts Y y0 ∪ T) := by
  intro e he u hu w hw
  by_cases hc : e ∈ G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)
  · have hce : e = e0 := Finset.mem_singleton.mp (hcross hc)
    rw [hce, he0] at hu hw
    have hmemC : ∀ x : V, x ∈ s(y0, t0) → x ∈ G.compVerts Y y0 ∪ T := by
      intro x hx
      rcases Sym2.mem_iff.mp hx with h | h
      · rw [h]; exact mem_union_left _ (G.famCompVerts_self hy0)
      · rw [h]; exact mem_union_right _ ht0
    exact ⟨fun _ => hmemC w hw, fun _ => hmemC u hu⟩
  · have hYT : e ∈ G.edgesIn Y ∪ G.edgesIn T := by
      by_contra hn
      exact hc (mem_sdiff.mpr ⟨he, hn⟩)
    rcases mem_union.mp hYT with hY | hT
    · have hu_Y : u ∈ Y := (G.inPi_zero_mono_mem_edgesIn.mp hY) u hu
      have hw_Y : w ∈ Y := (G.inPi_zero_mono_mem_edgesIn.mp hY) w hw
      have hiff := G.mp_ec_compVerts Y y0 e hY u hu w hw
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · exact mem_union_left _ (hiff.mp h)
        · exact absurd hu_Y (disjoint_right.mp hdisj h)
      · intro h
        rcases mem_union.mp h with h | h
        · exact mem_union_left _ (hiff.mpr h)
        · exact absurd hw_Y (disjoint_right.mp hdisj h)
    · have hu_T : u ∈ T := (G.inPi_zero_mono_mem_edgesIn.mp hT) u hu
      have hw_T : w ∈ T := (G.inPi_zero_mono_mem_edgesIn.mp hT) w hw
      exact ⟨fun _ => mem_union_right _ hw_T, fun _ => mem_union_right _ hu_T⟩

theorem famGlue1_other_closed_mem_Y {X : Finset V} {v y : V} (h : (G.adjGraph X).Reachable v y)
    (hvy : v ≠ y) : v ∈ X := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hvy
  | cons hadj _ =>
    obtain ⟨hvX, -⟩ := hadj
    exact hvX

theorem famGlue1_other_closed_notmem {Y : Finset V} {v y0 : V} (hv0 : v ∉ G.compVerts Y y0)
    (h : y0 ∈ G.compVerts Y v) : False := by
  have hy0Y : y0 ∈ Y := (G.inPi_zero_mono_mem_compVerts.mp h).1
  have hreach : (G.adjGraph Y).Reachable v y0 := (G.inPi_zero_mono_mem_compVerts.mp h).2
  by_cases hvy : v = y0
  · exact hv0 (by rw [hvy]; exact G.famCompVerts_self hy0Y)
  · have hvY : v ∈ Y := G.famGlue1_other_closed_mem_Y hreach hvy
    exact hv0 (by rw [G.famCompVerts_eq_of_mem h]; exact G.famCompVerts_self hvY)

-- proof of `famGlue1_other_closed` by claude-haiku (fallback, compile round 1)
/-- With only the crossing edge `e0 = y0 t0`, a component `compVerts Y v` not
containing `y0` stays edge-closed in `G[Y ∪ T]`.
Proof: edges in `G.edgesIn Y`: `mp_ec_compVerts`; edges in `G.edgesIn T`: no
end in `Y`; `e0`: `y0 ∉ compVerts Y v` (else `famCompVerts_eq_of_mem` puts
`v` in `compVerts Y y0`) and `t0 ∉ Y`. -/
theorem famGlue1_other_closed {Y T : Finset V} (hdisj : Disjoint Y T) {e0 : E} {y0 t0 : V}
    (ht0 : t0 ∈ T) (he0 : G.ends e0 = s(y0, t0))
    (hcross : G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T) ⊆ {e0}) {v : V}
    (hv0 : v ∉ G.compVerts Y y0) :
    G.EdgeClosed (Y ∪ T) (G.compVerts Y v) := by
  intro e he u hu w hw
  by_cases hc : e ∈ G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)
  · have hce : e = e0 := Finset.mem_singleton.mp (hcross hc)
    rw [hce, he0] at hu hw
    have hnC : ∀ x : V, x ∈ s(y0, t0) → x ∉ G.compVerts Y v := by
      intro x hx hxC
      rcases Sym2.mem_iff.mp hx with h | h
      · rw [h] at hxC
        exact G.famGlue1_other_closed_notmem hv0 hxC
      · rw [h] at hxC
        exact disjoint_right.mp hdisj ht0 ((G.inPi_zero_mono_mem_compVerts.mp hxC).1)
    exact ⟨fun h => absurd h (hnC u hu), fun h => absurd h (hnC w hw)⟩
  · have hYT : e ∈ G.edgesIn Y ∪ G.edgesIn T := by
      by_contra hn
      exact hc (mem_sdiff.mpr ⟨he, hn⟩)
    rcases mem_union.mp hYT with hY | hT
    · exact G.mp_ec_compVerts Y v e hY u hu w hw
    · have hu_T : u ∈ T := (G.inPi_zero_mono_mem_edgesIn.mp hT) u hu
      have hw_T : w ∈ T := (G.inPi_zero_mono_mem_edgesIn.mp hT) w hw
      constructor
      · intro h
        exact absurd (G.famCompVerts_sub Y v h) (disjoint_right.mp hdisj hu_T)
      · intro h
        exact absurd (G.famCompVerts_sub Y v h) (disjoint_right.mp hdisj hw_T)

-- proof of `famInPi_glue1` by claude-haiku (fallback, compile round 1)
/-- Gluing a tree `T` along exactly one edge `e0 = y0 t0` keeps `Π_r`.
Proof: for `v ∈ C* = compVerts Y y0 ∪ T`: `famCompVerts_eq_of_closed`
(`famGlue1_closed`, `famGlue1_conn`) gives `compVerts (Y ∪ T) v = C*`; then
`famEdgesIn_union_sub` (with `C = compVerts Y y0`) bounds `|E(C*)|` by
`|E(compVerts Y y0)| + |E(T)| + 1`, and `famInPi_comp_bound` for `Y` at `y0`,
`htree` and `|C*| = |compVerts Y y0| + |T|` (disjoint) finish. For
`v ∉ C*` (so `v ∈ Y`): `famGlue1_other_closed` and `famComp_conn` give
`compVerts (Y ∪ T) v = compVerts Y v`, and `hY v`. -/
theorem famInPi_glue1 {r : ℕ} {Y T : Finset V} (hdisj : Disjoint Y T)
    (hconnT : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b)
    (htree : (G.edgesIn T).card + 1 ≤ T.card) {e0 : E} {y0 t0 : V}
    (hy0 : y0 ∈ Y) (ht0 : t0 ∈ T) (he0 : G.ends e0 = s(y0, t0))
    (hcross : G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T) ⊆ {e0}) (hY : G.InPi r Y) :
    G.InPi r (Y ∪ T) := by
  intro v hv
  by_cases hvC : v ∈ G.compVerts Y y0 ∪ T
  · have hconn : ∀ w ∈ G.compVerts Y y0 ∪ T,
        (G.adjGraph (G.compVerts Y y0 ∪ T)).Reachable v w :=
      fun w hw => G.famGlue1_conn hdisj hconnT hy0 ht0 he0 v hvC w hw
    have hCsub : G.compVerts Y y0 ∪ T ⊆ Y ∪ T := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ (G.famCompVerts_sub Y y0 h)
      · exact mem_union_right _ h
    have hcomp : G.compVerts (Y ∪ T) v = G.compVerts Y y0 ∪ T :=
      G.famCompVerts_eq_of_closed hCsub hvC (G.famGlue1_closed hdisj hy0 ht0 he0 hcross) hconn
    have hCY : G.compVerts Y y0 ⊆ Y := G.famCompVerts_sub Y y0
    have hdCT : Disjoint (G.compVerts Y y0) T := Finset.disjoint_of_subset_left hCY hdisj
    have hX := G.famEdgesIn_union_sub hCY hdisj
    have hcr : (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).card ≤ 1 := by
      have := Finset.card_le_card hcross
      simpa using this
    have hE1 : (G.edgesIn (G.compVerts Y y0 ∪ T)).card ≤
        (G.edgesIn (G.compVerts Y y0)).card + (G.edgesIn T).card + 1 := by
      have h1 := Finset.card_le_card hX
      have h2 := Finset.card_union_le (G.edgesIn (G.compVerts Y y0) ∪ G.edgesIn T)
        (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T))
      have h3 := Finset.card_union_le (G.edgesIn (G.compVerts Y y0)) (G.edgesIn T)
      omega
    have hsz : (G.compVerts Y y0 ∪ T).card = (G.compVerts Y y0).card + T.card :=
      Finset.card_union_of_disjoint hdCT
    have hb := G.famInPi_comp_bound hY hy0
    rw [G.famCompEdges_eq, hcomp]
    omega
  · have hvY : v ∈ Y := by
      rcases mem_union.mp hv with h | h
      · exact h
      · exact absurd (mem_union_right _ h) hvC
    have hv0 : v ∉ G.compVerts Y y0 := fun h => hvC (mem_union_left _ h)
    have hcomp : G.compVerts (Y ∪ T) v = G.compVerts Y v :=
      G.famCompVerts_eq_of_closed (fun x hx => mem_union_left _ (G.famCompVerts_sub Y v hx))
        (G.famCompVerts_self hvY) (G.famGlue1_other_closed hdisj ht0 he0 hcross hv0)
        (fun w hw => G.famComp_conn (G.famCompVerts_self hvY) hw)
    rw [G.famCompEdges_eq, hcomp]
    exact G.famInPi_comp_bound hY hvY

-- proof of `famInPi_glue_tree` by claude-haiku (fallback, compile round 1)
/-- Gluing a tree `T` along at most one edge keeps `Π_r`.
Proof: if there is no crossing edge, `famInPi_glue0` with `famInPi_of_conn`
for `T` (`|E(T)| + 1 ≤ |T| ≤ |T| + r`). Otherwise the crossing set is `{e0}`
(`card_le_one`), `famCrossing_ends` gives `y0, t0`, and `famInPi_glue1`. -/
theorem famInPi_glue_tree {r : ℕ} {Y T : Finset V} (hdisj : Disjoint Y T)
    (hconnT : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b)
    (htree : (G.edgesIn T).card + 1 ≤ T.card)
    (hcross : (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).card ≤ 1) (hY : G.InPi r Y) :
    G.InPi r (Y ∪ T) := by
  by_cases hc : (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).Nonempty
  · obtain ⟨e, he⟩ := hc
    have hsub : G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T) ⊆ {e} := fun x hx =>
      Finset.mem_singleton.mpr (Finset.card_le_one.mp hcross x hx e he)
    obtain ⟨y0, hy0, t0, ht0, he0⟩ := G.famCrossing_ends hdisj he
    exact G.famInPi_glue1 hdisj hconnT htree hy0 ht0 he0 hsub hY
  · have hcr : G.edgesIn (Y ∪ T) ⊆ G.edgesIn Y ∪ G.edgesIn T := by
      intro e he
      by_contra hn
      exact hc ⟨e, mem_sdiff.mpr ⟨he, hn⟩⟩
    exact G.famInPi_glue0 hdisj hcr hY (G.famInPi_of_conn (r := r) hconnT (by omega))

-- proof of `famNumComp_union_le` by claude-haiku (fallback, compile round 1)
/-- Adding a connected nonempty `T` adds at most one component.
Proof: `rep_exists` for `Y` gives `R`; `M = insert t0 R` (`t0 ∈ T`) is a
subset of `Y ∪ T` meeting all components of `G[Y ∪ T]` (vertices of `Y` reach
`R` in `G[Y]`, vertices of `T` reach `t0` in `G[T]`, then `famReach_mono`);
`numComp_le_of_meets` and `card_insert_le`. -/
theorem famNumComp_union_le {Y T : Finset V} (hT : T.Nonempty)
    (hconnT : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b) :
    G.numComp (Y ∪ T) ≤ G.numComp Y + 1 := by
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨R, hRY, hRcard, hR⟩ := G.rep_exists Y
  have hMX : insert t0 R ⊆ Y ∪ T := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact mem_union_right _ ht0
    · exact mem_union_left _ (hRY h)
  have hMeet : G.MeetsAllComps (Y ∪ T) (insert t0 R) := by
    intro v hv
    rcases mem_union.mp hv with hvY | hvT
    · obtain ⟨w, hwR, hvw⟩ := hR v hvY
      exact ⟨w, mem_insert_of_mem hwR, G.famReach_mono (fun x hx => mem_union_left _ hx) hvw⟩
    · have hr : (G.adjGraph T).Reachable v t0 := hconnT v hvT t0 ht0
      exact ⟨t0, mem_insert_self _ _, G.famReach_mono (fun x hx => mem_union_right _ hx) hr⟩
  have h1 := G.numComp_le_of_meets (Y ∪ T) (insert t0 R) hMX hMeet
  have h2 := card_insert_le t0 R
  omega

-- proof of `famNumComp_union_le_cross` by claude-haiku (fallback, compile round 1)
/-- Adding a connected `T` with a crossing edge adds no component.
Proof: `famCrossing_ends` gives `e = y0 t0`. With `R` from `rep_exists` for `Y`,
`R` meets all components of `G[Y ∪ T]`: a vertex of `T` reaches `t0` in `G[T]`,
`t0 ~ y0` in `G[Y ∪ T]` (via `e`, `y0 ≠ t0`), and `y0` reaches `R` in `G[Y]`;
`famReach_mono` throughout. `numComp_le_of_meets`. -/
theorem famNumComp_union_le_cross {Y T : Finset V} (hdisj : Disjoint Y T)
    (hconnT : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b) {e : E}
    (he : e ∈ G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)) :
    G.numComp (Y ∪ T) ≤ G.numComp Y := by
  obtain ⟨y0, hy0, t0, ht0, he0⟩ := G.famCrossing_ends hdisj he
  obtain ⟨R, hRY, hRcard, hR⟩ := G.rep_exists Y
  have hMX : R ⊆ Y ∪ T := fun x hx => mem_union_left _ (hRY hx)
  have hMeet : G.MeetsAllComps (Y ∪ T) R := by
    intro v hv
    rcases mem_union.mp hv with hvY | hvT
    · obtain ⟨w, hwR, hvw⟩ := hR v hvY
      exact ⟨w, hwR, G.famReach_mono (fun x hx => mem_union_left _ hx) hvw⟩
    · obtain ⟨w, hwR, hy0w⟩ := hR y0 hy0
      have hvt0 : (G.adjGraph (Y ∪ T)).Reachable v t0 :=
        G.famReach_mono (fun x hx => mem_union_right _ hx) (hconnT v hvT t0 ht0)
      have hne : t0 ≠ y0 := fun h => Finset.disjoint_left.mp hdisj hy0 (by rw [← h]; exact ht0)
      have hadj : (G.adjGraph (Y ∪ T)).Adj t0 y0 :=
        ⟨mem_union_right _ ht0, mem_union_left _ hy0, hne, e, by rw [he0, Sym2.eq_swap]⟩
      have hy0w' : (G.adjGraph (Y ∪ T)).Reachable y0 w :=
        G.famReach_mono (fun x hx => mem_union_left _ hx) hy0w
      exact ⟨w, hwR, hvt0.trans (hadj.reachable.trans hy0w')⟩
  have h1 := G.numComp_le_of_meets (Y ∪ T) R hMX hMeet
  omega

-- proof of `famExcess_glue_le` by claude-haiku (fallback, compile round 1)
/-- Gluing a tree along at most one edge does not increase the excess.
Proof: unfold `excess`. `famEdgesIn_union_sub` with `C = Y` and
`card_union_le` give `|E(Y ∪ T)| ≤ |E(Y)| + |E(T)| + j` (`j` = number of
crossing edges `≤ 1`), `card_union_of_disjoint` gives `|Y ∪ T| = |Y| + |T|`.
If `j = 0` use `famNumComp_union_le`, if `j = 1` use
`famNumComp_union_le_cross`; with `htree`, `push_cast; omega`. -/
theorem famExcess_glue_le {Y T : Finset V} (hdisj : Disjoint Y T) (hT : T.Nonempty)
    (hconnT : ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b)
    (htree : (G.edgesIn T).card + 1 ≤ T.card)
    (hcross : (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).card ≤ 1) :
    G.excess (Y ∪ T) ≤ G.excess Y := by
  unfold excess
  have hX := G.famEdgesIn_union_sub (subset_refl Y) hdisj
  have hE1 : (G.edgesIn (Y ∪ T)).card ≤
      (G.edgesIn Y).card + (G.edgesIn T).card +
        (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).card := by
    have h1 := Finset.card_le_card hX
    have h2 := Finset.card_union_le (G.edgesIn Y ∪ G.edgesIn T)
      (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T))
    have h3 := Finset.card_union_le (G.edgesIn Y) (G.edgesIn T)
    omega
  have hU : (Y ∪ T).card = Y.card + T.card := Finset.card_union_of_disjoint hdisj
  by_cases hj : (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).card = 0
  · have h1 := G.famNumComp_union_le (Y := Y) (T := T) hT hconnT
    omega
  · obtain ⟨e, he⟩ : (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).Nonempty :=
      Finset.card_pos.mp (by omega)
    have h1 := G.famNumComp_union_le_cross hdisj hconnT he
    omega

end MGraph

end SubexpDeletion
