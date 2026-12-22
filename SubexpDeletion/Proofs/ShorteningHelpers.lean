module

public import SubexpDeletion.Shortening
public import SubexpDeletion.Forest
public import SubexpDeletion.Proofs.ExcessNonneg
public import SubexpDeletion.Proofs.MarkersExists

@[expose] public section

/-!
# Helpers for `lem:shortening`: graph and finset facts

General facts used by `SubexpDeletion.Proofs.ShorteningMain`.

Conventions. For states `s t : ShortState V E` and a vertex set `Y`, the
hypothesis

`∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ Y) → e ∈ s.edges ∧ s.ends e = t.ends e`

("every live edge of `t` inside `Y` is a live edge of `s` with the same ends")
is called `Sub t s Y` in the docstrings below. If both `Sub t s X` and
`Sub s t X` hold, the two states have the same graph on `X`.

Decidability: statements with `open Classical in` filter with classical instances, while
`MGraph.edgesIn`, `edgesBetween`, `compEdges` (in `SubexpDeletion.Basic`) may have
structured instances. When `rw` fails although the terms print identically, use
`convert h using 2` followed by `ext; simp`, or `Finset.filter_congr_decidable`.

Already-proved facts reused from `SubexpDeletion.Forest`:
`MGraph.inPi_zero_mono_mem_edgesIn`, `MGraph.inPi_zero_mono_mem_compVerts`,
`MGraph.inPi_zero_mono_mem_compEdges` (membership in `edgesIn`, `compVerts`,
`compEdges`), `MGraph.inPi_zero_mono_cross` (a walk leaving a set has a
boundary edge), `MGraph.inPi_zero_insert_pendant_closed`; from
`SubexpDeletion.Proofs.ExcessNonneg`: `MGraph.excess_nonneg`; from
`SubexpDeletion.Proofs.MarkersExists`: `MGraph.numComp_le_of_meets`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SubexpDeletion

namespace ShortState

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-! ### Walks and general multigraph facts -/

/-- Transport of reachability along a map, keeping an invariant `P`. -/
theorem short_reach_map {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) (f : α → β)
    (P : α → Prop) (h : ∀ a b, P a → G.Adj a b → P b ∧ H.Reachable (f a) (f b))
    {x y : α} (hx : P x) (hxy : G.Reachable x y) : P y ∧ H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
  | cons hadj _ ih =>
    obtain ⟨hb, hr⟩ := h _ _ hx hadj
    obtain ⟨hy, hr'⟩ := ih hb
    exact ⟨hy, hr.trans hr'⟩

/-- A component of `G[X]` lies in `X`. -/
theorem short_compVerts_subset {W : Type*} [Fintype W] (G : MGraph V W) (X : Finset V) (v : V) :
    G.compVerts X v ⊆ X := by
  intro w hw
  exact ((MGraph.inPi_zero_mono_mem_compVerts G).mp hw).1

/-- `v ∈ X` lies in its own component. -/
theorem short_mem_compVerts_self {W : Type*} [Fintype W] (G : MGraph V W) {X : Finset V} {v : V}
    (hv : v ∈ X) : v ∈ G.compVerts X v :=
  (MGraph.inPi_zero_mono_mem_compVerts G).mpr ⟨hv, SimpleGraph.Reachable.refl v⟩

-- proof of `short_compVerts_eq_of_mem` by claude-haiku (fallback, compile round 3)
/-- Two vertices of one component have the same component.
Proof idea: `w ∈ compVerts X v` gives `Reachable v w`; then for every `z`,
`Reachable w z ↔ Reachable v z` by `Reachable.trans`/`symm`; use `Finset.filter_congr`
after unfolding `MGraph.compVerts`. -/
theorem short_compVerts_eq_of_mem {W : Type*} [Fintype W] (G : MGraph V W) {X : Finset V}
    {v w : V} (hw : w ∈ G.compVerts X v) : G.compVerts X w = G.compVerts X v := by
  classical
  obtain ⟨_, hvw⟩ := (MGraph.inPi_zero_mono_mem_compVerts G).mp hw
  unfold MGraph.compVerts
  apply Finset.filter_congr
  intro z _
  exact ⟨fun h => hvw.trans h, fun h => hvw.symm.trans h⟩

-- proof of `short_compVerts_closed` by claude-haiku (fallback, compile round 1)
/-- A component is closed under adjacency of `G[X]`.
Proof idea: `a ∈ compVerts X v` gives `a ∈ X` and `Reachable v a`; the adjacency gives
`b ∈ X` (from the definition of `adjGraph`) and `Reachable v b` by `trans hab.reachable`. -/
theorem short_compVerts_closed {W : Type*} [Fintype W] (G : MGraph V W) {X : Finset V}
    {v a b : V} (ha : a ∈ G.compVerts X v) (hab : (G.adjGraph X).Adj a b) :
    b ∈ G.compVerts X v := by
  obtain ⟨_, hva⟩ := (MGraph.inPi_zero_mono_mem_compVerts G).mp ha
  exact (MGraph.inPi_zero_mono_mem_compVerts G).mpr ⟨hab.2.1, hva.trans hab.reachable⟩

-- proof of `short_compVerts_of_not_mem` by claude-haiku (fallback, compile round 1)
/-- The component of a vertex outside `X` is empty.
Proof idea: if `w ∈ compVerts X v`, then `w ∈ X` and `Reachable v w` in `adjGraph X`;
`v ∉ X` has no neighbours (an `Adj v _` needs `v ∈ X`), so a walk from `v` is `nil`
(case on the walk) and `w = v ∉ X`. -/
theorem short_compVerts_of_not_mem {W : Type*} [Fintype W] (G : MGraph V W) {X : Finset V}
    {v : V} (hv : v ∉ X) : G.compVerts X v = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
  obtain ⟨hwX, hr⟩ := (MGraph.inPi_zero_mono_mem_compVerts G).mp hw
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact hv hwX
  | cons h _ => exact hv h.1

-- proof of `short_compEdges_eq` by claude-haiku (fallback, compile round 1)
/-- The edges of a component are the edges induced by its vertex set.
Proof idea: `ext e`; use `inPi_zero_mono_mem_compEdges` and `inPi_zero_mono_mem_edgesIn`;
`compVerts X v ⊆ X` (`short_compVerts_subset`) gives the direction `←`. -/
theorem short_compEdges_eq {W : Type*} [Fintype W] (G : MGraph V W) (X : Finset V) (v : V) :
    G.compEdges X v = G.edgesIn (G.compVerts X v) := by
  ext e
  simp only [MGraph.compEdges, MGraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨fun x hx => short_compVerts_subset G X v (h x hx), h⟩

-- proof of `short_numComp_eq` by claude-haiku (fallback, compile round 2)
/-- The number of components is the number of distinct component vertex sets.
Proof idea: unfold `MGraph.numComp`. The map `c ↦ ` (vertices of `c` in `X`) sends
`connectedComponentMk w` to `compVerts X w`; for `w, w' ∈ X`,
`connectedComponentMk w = connectedComponentMk w' ↔ Reachable w w' ↔
compVerts X w = compVerts X w'` (use `SimpleGraph.ConnectedComponent.eq`,
`short_compVerts_eq_of_mem`, `short_mem_compVerts_self`). So both images have the same
card; e.g. show `X.image (compVerts X) = (X.image mk).image g` for a suitable `g`
and use `card_image_of_injOn`. -/
theorem short_numComp_eq {W : Type*} [Fintype W] (G : MGraph V W) (X : Finset V) :
    G.numComp X = (X.image (G.compVerts X)).card := by
  classical
  unfold MGraph.numComp
  have key : ∀ w ∈ X, ∀ w' ∈ X,
      (G.adjGraph X).connectedComponentMk w = (G.adjGraph X).connectedComponentMk w' ↔
        G.compVerts X w = G.compVerts X w' := by
    intro w hw w' hw'
    constructor
    · intro h
      have hr : (G.adjGraph X).Reachable w w' := SimpleGraph.ConnectedComponent.eq.mp h
      have hmem : w' ∈ G.compVerts X w := (MGraph.inPi_zero_mono_mem_compVerts G).mpr ⟨hw', hr⟩
      exact (short_compVerts_eq_of_mem G hmem).symm
    · intro h
      have hmem : w' ∈ G.compVerts X w' := short_mem_compVerts_self G hw'
      rw [← h] at hmem
      exact SimpleGraph.ConnectedComponent.eq.mpr
        ((MGraph.inPi_zero_mono_mem_compVerts G).mp hmem).2
  set P : Finset ((G.adjGraph X).ConnectedComponent × Finset V) :=
    X.image fun w => ((G.adjGraph X).connectedComponentMk w, G.compVerts X w) with hP
  have h1 : X.image (G.adjGraph X).connectedComponentMk = P.image Prod.fst := by
    rw [hP, Finset.image_image]; rfl
  have h2 : X.image (G.compVerts X) = P.image Prod.snd := by
    rw [hP, Finset.image_image]; rfl
  have hfst : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q := by
    intro p hp q hq hpq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq
    exact Prod.ext hpq ((key w hw w' hw').mp hpq)
  have hsnd : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q := by
    intro p hp q hq hpq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq
    exact Prod.ext ((key w hw w' hw').mpr hpq) hpq
  rw [h1, h2, Finset.card_image_of_injOn (f := Prod.fst) (s := P) (fun p hp q hq h => hfst p hp q hq h),
    Finset.card_image_of_injOn (f := Prod.snd) (s := P) (fun p hp q hq h => hsnd p hp q hq h)]

-- proof of `short_reach_in_comp` by claude-haiku (fallback, compile round 1)
/-- Inside its own vertex set, a component is connected.
Proof idea: `short_reach_map` with `f = id`, `P := (· ∈ compVerts X v)`,
`G := adjGraph X`, `H := adjGraph (compVerts X v)`: an `adjGraph X`-step from a vertex of
the component stays in it (`short_compVerts_closed`) and is an `H`-adjacency
(same edge; both ends in the component), so `Adj.reachable`. Apply it to
`Reachable v w` (from membership) starting at `v` (`short_mem_compVerts_self`). -/
theorem short_reach_in_comp {W : Type*} [Fintype W] (G : MGraph V W) {X : Finset V} {v w : V}
    (hv : v ∈ X) (hw : w ∈ G.compVerts X v) :
    (G.adjGraph (G.compVerts X v)).Reachable v w := by
  have hP : ∀ a b, a ∈ G.compVerts X v → (G.adjGraph X).Adj a b →
      b ∈ G.compVerts X v ∧ (G.adjGraph (G.compVerts X v)).Reachable a b := by
    intro a b ha hab
    have hb : b ∈ G.compVerts X v := short_compVerts_closed G ha hab
    exact ⟨hb, SimpleGraph.Adj.reachable
      (show (G.adjGraph (G.compVerts X v)).Adj a b from
        ⟨ha, hb, hab.2.2.1, hab.2.2.2⟩)⟩
  exact (short_reach_map (G.adjGraph X) (G.adjGraph (G.compVerts X v)) id
    (fun z => z ∈ G.compVerts X v) hP (short_mem_compVerts_self G hv)
    ((MGraph.inPi_zero_mono_mem_compVerts G).mp hw).2).2

-- proof of `short_numComp_comp` by claude-haiku (fallback, compile round 3)
/-- A component has exactly one component.
Proof idea: `≤ 1`: `MGraph.numComp_le_of_meets` with `M = {v}` and
`short_reach_in_comp` (reachability is symmetric). `≥ 1`: the image in `numComp` is
nonempty since `v ∈ compVerts X v`. -/
theorem short_numComp_comp {W : Type*} [Fintype W] (G : MGraph V W) {X : Finset V} {v : V}
    (hv : v ∈ X) : G.numComp (G.compVerts X v) = 1 := by
  classical
  unfold MGraph.numComp
  rw [Finset.card_eq_one]
  refine ⟨(G.adjGraph (G.compVerts X v)).connectedComponentMk v, ?_⟩
  ext c
  simp only [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr (short_reach_in_comp G hv hw).symm
  · rintro rfl
    exact ⟨v, short_mem_compVerts_self G hv, rfl⟩

/-! ### Finset arithmetic -/

-- proof of `short_card_filter_le_sum` by claude-haiku (fallback, compile round 1)
/-- If `f ≥ 2` on `W`, the number of `x ∈ W` with `f x ≥ 3` is at most
`∑ (f x - 2)`.
Proof idea: `∑_{x ∈ W} (f x - 2) ≥ ∑_{x ∈ W.filter (3 ≤ f ·)} (f x - 2) ≥
∑_{filter} 1` (`Finset.sum_le_sum_of_subset_of_nonneg`, then `Finset.sum_le_sum`),
and the last sum is the card (`Finset.sum_const`, `nsmul_one`). Work in `ℤ`. -/
theorem short_card_filter_le_sum {α : Type*} (W : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ W, 2 ≤ f x) :
    ((W.filter (fun x => 3 ≤ f x)).card : ℤ) ≤ ∑ x ∈ W, ((f x : ℤ) - 2) := by
  have h1 : ((W.filter (fun x => 3 ≤ f x)).card : ℤ) =
      ∑ x ∈ W.filter (fun x => 3 ≤ f x), (1 : ℤ) := by
    simp
  rw [h1]
  calc ∑ x ∈ W.filter (fun x => 3 ≤ f x), (1 : ℤ)
      ≤ ∑ x ∈ W.filter (fun x => 3 ≤ f x), ((f x : ℤ) - 2) := by
        apply Finset.sum_le_sum
        intro x hx
        have := (Finset.mem_filter.mp hx).2
        omega
    _ ≤ ∑ x ∈ W, ((f x : ℤ) - 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hxW _
        have := hf x hxW
        omega

-- proof of `short_sym2_sum` by claude-haiku (fallback, compile round 3)
open Classical in
/-- Degree contribution of one edge with ends `a, b` to the vertices of `W`: a loop
`s(a, a)` gives 2 at `a`, otherwise 1 at each end.
Proof idea: case `a = b`: `s(a,a) = s(x,x) ↔ x = a` (`Sym2.eq_iff`), so the sum is
`if a ∈ W then 2 else 0` (`Finset.sum_ite_eq'`). Case `a ≠ b`: no `x` has
`s(a,b) = s(x,x)`, and `x ∈ s(a,b) ↔ x = a ∨ x = b` (`Sym2.mem_iff`); split the sum
into the indicator of `a` plus the indicator of `b` (`Finset.sum_add_distrib` after
rewriting the summand pointwise). -/
theorem short_sym2_sum (W : Finset V) (a b : V) :
    ∑ x ∈ W, (if s(a, b) = s(x, x) then 2 else if x ∈ s(a, b) then 1 else 0) =
      (if a ∈ W then 1 else 0) + (if b ∈ W then 1 else 0) := by
  have key : ∀ x : V, (if s(a, b) = s(x, x) then 2 else if x ∈ s(a, b) then 1 else 0) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
    intro x
    by_cases hab : a = b
    · subst hab
      by_cases hx : a = x
      · subst hx; simp
      · simp [Sym2.eq_iff, hx, Ne.symm hx]
    · by_cases hxa : x = a
      · subst hxa
        simp [Sym2.eq_iff, hab, Ne.symm hab]
      · by_cases hxb : x = b
        · subst hxb
          simp [Sym2.eq_iff, hab, hxa]
        · simp [Sym2.eq_iff, hxa, hxb, hab]
          intro h1 h2
          exact hab (h1.trans h2.symm)
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_add_distrib,
    Finset.sum_ite_eq' W a (fun _ => (1 : ℕ)), Finset.sum_ite_eq' W b (fun _ => (1 : ℕ))]

-- proof of `short_map_eq_self` by claude-haiku (fallback, compile round 4)
/-- `Sym2.map` with `v ↦ u` fixes a pair not containing `v`.
Proof idea: `induction z using Sym2.ind`; `Sym2.map_pair_eq`; both `if`s are false
since `v ∉ s(a, b)` gives `a ≠ v` and `b ≠ v`. -/
theorem short_map_eq_self (u v : V) (z : Sym2 V) (h : v ∉ z) :
    Sym2.map (fun x => if x = v then u else x) z = z := by
  induction z using Sym2.ind with
  | h a b =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [Sym2.map_mk, if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)]

/-! ### Edge counts of `s.toM` as filters of `s.edges` -/

-- proof of `short_card_subtype_filter` by claude-haiku (fallback, compile round 3)
open Classical in
/-- Counting a filter of the subtype `{e // e ∈ F}` is counting the filter of `F`.
Proof idea: `rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]`, then
`congr 1; ext e; simp`. -/
theorem short_card_subtype_filter (F : Finset E) (P : E → Prop) :
    ((univ : Finset {e // e ∈ F}).filter (fun e => P e.1)).card = (F.filter P).card := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext e
  simp [Finset.mem_map, Finset.mem_filter, and_comm]

-- proof of `short_card_edgesIn` by claude-haiku (fallback, compile round 4)
open Classical in
/-- `|E(s[X])|` as a filter of the live edges.
Proof idea: unfold `MGraph.edgesIn`, `toM`; it is `short_card_subtype_filter`
(possibly after `convert`/`congr` to align decidability instances). -/
theorem short_card_edgesIn (s : ShortState V E) (X : Finset V) :
    (s.toM.edgesIn X).card = (s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ X)).card := by
  unfold MGraph.edgesIn toM
  convert short_card_subtype_filter s.edges (fun e => ∀ x ∈ s.ends e, x ∈ X) using 2
  all_goals (ext e; simp)

-- proof of `short_card_compEdges` by claude-opus (fallback, compile round 3)
open Classical in
/-- `|E(C)|` for the component `C` of `s[X]` at `v`, as a filter of the live edges.
Proof idea: `short_compEdges_eq` turns it into `edgesIn (compVerts X v)`; then
`short_card_edgesIn`. -/
theorem short_card_compEdges (s : ShortState V E) (X : Finset V) (v : V) :
    (s.toM.compEdges X v).card =
      (s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ s.toM.compVerts X v)).card := by
  rw [short_compEdges_eq]
  exact short_card_edgesIn s _

-- proof of `short_card_edgesBetween` by claude-haiku (fallback, compile round 2)
open Classical in
/-- `|E(X, Y)|` in `s.toM` as a filter of the live edges.
Proof idea: unfold `MGraph.edgesBetween`, `toM`; `short_card_subtype_filter`. -/
theorem short_card_edgesBetween (s : ShortState V E) (X Y : Finset V) :
    (s.toM.edgesBetween X Y).card =
      (s.edges.filter (fun e => ∃ x ∈ X, ∃ y ∈ Y, s.ends e = s(x, y))).card := by
  unfold MGraph.edgesBetween toM
  convert short_card_subtype_filter s.edges (fun e => ∃ x ∈ X, ∃ y ∈ Y, s.ends e = s(x, y)) using 2
  all_goals (ext e; simp)

-- proof of `short_adj_iff` by claude-haiku (fallback, compile round 2)
/-- Adjacency in `s.toM[X]`.
Proof idea: unfold `MGraph.adjGraph`, `toM`; an edge of the subtype is a live edge
(`⟨e, he⟩ ↦ e`, and conversely). -/
theorem short_adj_iff (s : ShortState V E) (X : Finset V) (a b : V) :
    (s.toM.adjGraph X).Adj a b ↔ a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∃ e ∈ s.edges, s.ends e = s(a, b) := by
  show (a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∃ e : {e // e ∈ s.edges}, s.ends e.1 = s(a, b)) ↔ _
  constructor
  · rintro ⟨ha, hb, hab, e, he⟩
    exact ⟨ha, hb, hab, e.1, e.2, he⟩
  · rintro ⟨ha, hb, hab, e, he, h⟩
    exact ⟨ha, hb, hab, ⟨e, he⟩, h⟩

/-! ### Comparing two states (`Sub t s Y`) -/

-- proof of `short_reach_sub` by claude-haiku (fallback, compile round 2)
/-- Under `Sub t s Y` and `Y ⊆ X`, reachability in `t[Y]` implies reachability in `s[X]`.
Proof idea: `short_reach_map` with `f = id`, `P := fun _ => True`: a `t[Y]`-adjacency
`a ~ b` comes from a live edge of `t` with ends `s(a, b) ⊆ Y` (`short_adj_iff`); by
`hsub` it is a live edge of `s` with the same ends, so `a ~ b` in `s[X]`. -/
theorem short_reach_sub (s t : ShortState V E) {X Y : Finset V} (hYX : Y ⊆ X)
    (hsub : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ Y) → e ∈ s.edges ∧ s.ends e = t.ends e)
    {a b : V} (h : (t.toM.adjGraph Y).Reachable a b) : (s.toM.adjGraph X).Reachable a b := by
  have key : ∀ x y : V, True → (t.toM.adjGraph Y).Adj x y →
      True ∧ (s.toM.adjGraph X).Reachable (id x) (id y) := by
    intro x y _ hxy
    rw [short_adj_iff] at hxy
    obtain ⟨hx, hy, hxy', e, he, hend⟩ := hxy
    have hmem : ∀ z ∈ t.ends e, z ∈ Y := by
      intro z hz
      rw [hend, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    obtain ⟨he', hse⟩ := hsub e he hmem
    refine ⟨trivial, ?_⟩
    apply SimpleGraph.Adj.reachable
    rw [short_adj_iff]
    exact ⟨hYX hx, hYX hy, hxy', e, he', hse.trans hend⟩
  exact (short_reach_map (t.toM.adjGraph Y) (s.toM.adjGraph X) id (fun _ => True) key trivial h).2

-- proof of `short_compVerts_sub` by claude-haiku (fallback, compile round 3)
/-- Under `Sub t s Y` and `Y ⊆ X`, a component of `t[Y]` lies in the component of `s[X]`
at the same vertex. Proof idea: membership (`inPi_zero_mono_mem_compVerts`) and
`short_reach_sub`. -/
theorem short_compVerts_sub (s t : ShortState V E) {X Y : Finset V} (hYX : Y ⊆ X)
    (hsub : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ Y) → e ∈ s.edges ∧ s.ends e = t.ends e)
    (v : V) : t.toM.compVerts Y v ⊆ s.toM.compVerts X v := by
  intro w hw
  obtain ⟨hwY, hr⟩ := (MGraph.inPi_zero_mono_mem_compVerts t.toM).mp hw
  have hr' := short_reach_sub s t hYX hsub hr
  exact (MGraph.inPi_zero_mono_mem_compVerts s.toM).mpr ⟨hYX hwY, hr'⟩

-- proof of `short_filter_card_sub` by claude-haiku (fallback, compile round 2)
open Classical in
/-- Under `Sub t s Y`, for `W ⊆ Y` the live edges of `t` inside `W` are at most the live
edges of `s` inside `W`. Proof idea: `Finset.card_le_card` with the inclusion of filters
(an edge of `t` inside `W ⊆ Y` is, by `hsub`, a live edge of `s` with the same ends). -/
theorem short_filter_card_sub (s t : ShortState V E) {Y W : Finset V} (hWY : W ⊆ Y)
    (hsub : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ Y) → e ∈ s.edges ∧ s.ends e = t.ends e) :
    (t.edges.filter (fun e => ∀ x ∈ t.ends e, x ∈ W)).card ≤
      (s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ W)).card := by
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  obtain ⟨het, hW⟩ := he
  have hY : ∀ x ∈ t.ends e, x ∈ Y := fun x hx => hWY (hW x hx)
  obtain ⟨hes, hse⟩ := hsub e het hY
  exact ⟨hes, fun x hx => hW x (by rw [← hse]; exact hx)⟩

-- proof of `short_growth_step` by claude-haiku (fallback, compile round 2)
open Classical in
/-- Adding a vertex `x ∉ W` joined by a live edge to `w ∈ W` adds at least one induced edge.
Proof idea: the filter for `insert x W` contains the filter for `W` and also `e`, which is
not in the filter for `W` (its end `x ∉ W`); so `card (insert e F) ≤ card F'` with
`card_insert_of_not_mem`. -/
theorem short_growth_step (s : ShortState V E) {W : Finset V} {x w : V} {e : E}
    (hx : x ∉ W) (hw : w ∈ W) (he : e ∈ s.edges) (hends : s.ends e = s(x, w)) :
    (s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ W)).card + 1 ≤
      (s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ insert x W)).card := by
  have hnot : e ∉ s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ W) := by
    intro h
    obtain ⟨_, hW⟩ := Finset.mem_filter.mp h
    have hxW : x ∈ W := hW x (by rw [hends]; exact Sym2.mem_mk_left x w)
    exact hx hxW
  have hsub : insert e (s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ W)) ⊆
      s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ insert x W) := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · refine Finset.mem_filter.mpr ⟨he, fun y hy => ?_⟩
      rw [hends] at hy
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hw
    · obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨hf1, fun y hy => Finset.mem_insert_of_mem (hf2 y hy)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at this
  exact this

-- proof of `short_comp_boundary` by claude-haiku (fallback, compile round 2)
/-- A nonempty proper subset `W` of a component has a boundary edge leaving it inside the
component.
Proof idea: take `w₀ ∈ W`; `w₀` and `c` are both reachable from `v` in `s.toM.adjGraph X`,
so `Reachable w₀ c`. `MGraph.inPi_zero_mono_cross` gives `a ∈ W`, `b ∉ W` with
`Adj a b`; `b` is in the component (`short_compVerts_closed`, `a ∈ W ⊆` component), and
`short_adj_iff` gives a live edge with ends `s(a, b) = s(b, a)` (`Sym2.eq_swap`). -/
theorem short_comp_boundary (s : ShortState V E) {X W : Finset V} {v c : V}
    (hW : W ⊆ s.toM.compVerts X v) (hne : W.Nonempty) (hc : c ∈ s.toM.compVerts X v)
    (hcW : c ∉ W) :
    ∃ x ∈ s.toM.compVerts X v, x ∉ W ∧ ∃ w ∈ W, ∃ e ∈ s.edges, s.ends e = s(x, w) := by
  obtain ⟨w0, hw0⟩ := hne
  obtain ⟨_, hv0⟩ := (MGraph.inPi_zero_mono_mem_compVerts s.toM).mp (hW hw0)
  obtain ⟨_, hvc⟩ := (MGraph.inPi_zero_mono_mem_compVerts s.toM).mp hc
  obtain ⟨x, y, hxW, hyW, hadj⟩ :=
    MGraph.inPi_zero_mono_cross (s.toM.adjGraph X) W w0 c hw0 hcW (hv0.symm.trans hvc)
  have hxC : x ∈ s.toM.compVerts X v := hW hxW
  have hyC : y ∈ s.toM.compVerts X v := short_compVerts_closed s.toM hxC hadj
  obtain ⟨_, _, _, e, he, hend⟩ := (short_adj_iff s X x y).mp hadj
  exact ⟨y, hyC, hyW, x, hxW, e, he, by rw [hend, Sym2.eq_swap]⟩

-- proof of `short_growth` by claude-haiku (fallback, compile round 2)
open Classical in
/-- Growth inside a component: for a nonempty `W ⊆ C = compVerts X v`,
`|E(W)| - |W| ≤ |E(C)| - |C|` (edges counted as live edges inside the set).
Proof idea: strong induction on `(C \ W).card` (generalising `W`). If `W = C`, equality.
Otherwise pick `c ∈ C \ W`, get a boundary vertex `x ∈ C \ W` with an edge to `W`
(`short_comp_boundary`), apply `short_growth_step` and the induction hypothesis to
`insert x W` (`(C \ insert x W).card < (C \ W).card`). -/
theorem short_growth (s : ShortState V E) {X W : Finset V} {v : V}
    (hW : W ⊆ s.toM.compVerts X v) (hne : W.Nonempty) :
    (s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ W)).card + (s.toM.compVerts X v).card ≤
      (s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ s.toM.compVerts X v)).card + W.card := by
  have main : ∀ n : ℕ, ∀ W : Finset V, (s.toM.compVerts X v \ W).card = n →
      W ⊆ s.toM.compVerts X v → W.Nonempty →
      (s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ W)).card + (s.toM.compVerts X v).card ≤
        (s.edges.filter (fun e => ∀ y ∈ s.ends e, y ∈ s.toM.compVerts X v)).card + W.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W hn hW hne
      by_cases hex : ∃ c ∈ s.toM.compVerts X v, c ∉ W
      · obtain ⟨c, hc, hcW⟩ := hex
        obtain ⟨x, hxC, hxW, w, hwW, e, he, hends⟩ :=
          short_comp_boundary s hW hne hc hcW
        have hxnot : x ∈ s.toM.compVerts X v \ W := Finset.mem_sdiff.mpr ⟨hxC, hxW⟩
        have hpos : 0 < (s.toM.compVerts X v \ W).card := Finset.card_pos.mpr ⟨x, hxnot⟩
        have hsub' : insert x W ⊆ s.toM.compVerts X v := Finset.insert_subset hxC hW
        have hlt : (s.toM.compVerts X v \ insert x W).card < n := by
          rw [← hn]
          calc (s.toM.compVerts X v \ insert x W).card
              ≤ ((s.toM.compVerts X v \ W).erase x).card := by
                apply Finset.card_le_card
                intro y hy
                rw [Finset.mem_sdiff] at hy
                rw [Finset.mem_erase]
                refine ⟨fun h => hy.2 (h ▸ Finset.mem_insert_self _ _), ?_⟩
                exact Finset.mem_sdiff.mpr ⟨hy.1, fun h => hy.2 (Finset.mem_insert_of_mem h)⟩
            _ = (s.toM.compVerts X v \ W).card - 1 := Finset.card_erase_of_mem hxnot
            _ < (s.toM.compVerts X v \ W).card := Nat.sub_lt hpos one_pos
        have hgs := short_growth_step s hxW hwW he hends
        have hih := ih _ hlt (insert x W) rfl hsub' ⟨x, Finset.mem_insert_self x W⟩
        rw [Finset.card_insert_of_notMem hxW] at hih
        omega
      · have hCW : s.toM.compVerts X v ⊆ W := fun c hc => by
          by_contra h
          exact hex ⟨c, hc, h⟩
        have hWC : W = s.toM.compVerts X v := Finset.Subset.antisymm hW hCW
        simp only [hWC, le_refl]
  exact main _ W rfl hW hne

-- proof of `short_inPi_sub` by claude-haiku (fallback, compile round 2)
/-- Subgraph monotonicity of `Π_r` (deleting vertices and edges): under `Y ⊆ X` and
`Sub t s Y`, `s[X] ∈ Π_r` implies `t[Y] ∈ Π_r`.
Proof idea: for `y ∈ Y` let `C' = t.toM.compVerts Y y` and `C = s.toM.compVerts X y`;
`C' ⊆ C` (`short_compVerts_sub`) and `y ∈ C'`. By `short_card_compEdges`,
`short_filter_card_sub` (with `W = C' ⊆ Y`) and `short_growth` (with `W = C'`):
`|E_t(C')| + |C| ≤ |E_s(C)| + |C'|`, and `h y` gives `|E_s(C)| + 1 ≤ |C| + r`. `omega`. -/
theorem short_inPi_sub (r : ℕ) (s t : ShortState V E) {X Y : Finset V} (hYX : Y ⊆ X)
    (hsub : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ Y) → e ∈ s.edges ∧ s.ends e = t.ends e)
    (h : s.toM.InPi r X) : t.toM.InPi r Y := by
  intro y hy
  have hX := hYX hy
  have h1 := h y hX
  have hCsub := short_compVerts_sub s t hYX hsub y
  have hyC' : y ∈ t.toM.compVerts Y y := short_mem_compVerts_self t.toM hy
  have hC' : t.toM.compVerts Y y ⊆ Y := short_compVerts_subset t.toM Y y
  have e1 := short_card_compEdges t Y y
  have e2 := short_card_compEdges s X y
  have e3 := short_filter_card_sub s t hC' hsub
  have e4 := short_growth s hCsub ⟨y, hyC'⟩
  omega

-- proof of `short_transfer_adj` by claude-haiku (fallback, compile round 2)
/-- Two states with the same graph on `X` (`Sub t s X` and `Sub s t X`) have the same
adjacency on `X`. Proof idea: `SimpleGraph.ext`, `short_adj_iff` both sides; transport the
edge with `h1`/`h2` (its ends `s(a, b)` lie in `X`). -/
theorem short_transfer_adj (s t : ShortState V E) {X : Finset V}
    (h1 : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ X) → e ∈ s.edges ∧ s.ends e = t.ends e)
    (h2 : ∀ e ∈ s.edges, (∀ x ∈ s.ends e, x ∈ X) → e ∈ t.edges ∧ t.ends e = s.ends e) :
    t.toM.adjGraph X = s.toM.adjGraph X := by
  ext a b
  rw [short_adj_iff, short_adj_iff]
  constructor
  · rintro ⟨ha, hb, hab, e, he, hend⟩
    have hmem : ∀ z ∈ t.ends e, z ∈ X := by
      intro z hz
      rw [hend, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    obtain ⟨hes, hse⟩ := h1 e he hmem
    exact ⟨ha, hb, hab, e, hes, hse.trans hend⟩
  · rintro ⟨ha, hb, hab, e, he, hend⟩
    have hmem : ∀ z ∈ s.ends e, z ∈ X := by
      intro z hz
      rw [hend, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    obtain ⟨het, hte⟩ := h2 e he hmem
    exact ⟨ha, hb, hab, e, het, hte.trans hend⟩

-- proof of `short_transfer_compVerts` by claude-haiku (fallback, compile round 2)
/-- Same graph on `X` gives the same components. Proof idea: unfold `MGraph.compVerts`,
rewrite with `short_transfer_adj`. -/
theorem short_transfer_compVerts (s t : ShortState V E) {X : Finset V}
    (h1 : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ X) → e ∈ s.edges ∧ s.ends e = t.ends e)
    (h2 : ∀ e ∈ s.edges, (∀ x ∈ s.ends e, x ∈ X) → e ∈ t.edges ∧ t.ends e = s.ends e)
    (v : V) : t.toM.compVerts X v = s.toM.compVerts X v := by
  unfold MGraph.compVerts
  rw [short_transfer_adj s t h1 h2]

/-- Same graph on `X` gives the same membership in `Π_r`. -/
theorem short_transfer_inPi (r : ℕ) (s t : ShortState V E) {X : Finset V}
    (h1 : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ X) → e ∈ s.edges ∧ s.ends e = t.ends e)
    (h2 : ∀ e ∈ s.edges, (∀ x ∈ s.ends e, x ∈ X) → e ∈ t.edges ∧ t.ends e = s.ends e) :
    t.toM.InPi r X ↔ s.toM.InPi r X :=
  ⟨short_inPi_sub r t s (subset_refl X) h2, short_inPi_sub r s t (subset_refl X) h1⟩

-- proof of `short_transfer_excess` by claude-haiku (fallback, compile round 1)
/-- Same graph on `X` gives the same excess.
Proof idea: `|E(t[X])| = |E(s[X])|` by `short_card_edgesIn` and `le_antisymm` of two
`short_filter_card_sub`; `numComp` agrees after unfolding `MGraph.numComp` and rewriting
with `short_transfer_adj`. Then unfold `MGraph.excess`. -/
theorem short_transfer_excess (s t : ShortState V E) {X : Finset V}
    (h1 : ∀ e ∈ t.edges, (∀ x ∈ t.ends e, x ∈ X) → e ∈ s.edges ∧ s.ends e = t.ends e)
    (h2 : ∀ e ∈ s.edges, (∀ x ∈ s.ends e, x ∈ X) → e ∈ t.edges ∧ t.ends e = s.ends e) :
    t.toM.excess X = s.toM.excess X := by
  have hcomp : t.toM.compVerts X = s.toM.compVerts X :=
    funext (short_transfer_compVerts s t h1 h2)
  have hc : t.toM.numComp X = s.toM.numComp X := by
    rw [short_numComp_eq, short_numComp_eq, hcomp]
  have he : (t.toM.edgesIn X).card = (s.toM.edgesIn X).card := by
    rw [short_card_edgesIn, short_card_edgesIn]
    apply le_antisymm
    · exact short_filter_card_sub s t (subset_refl X) h1
    · exact short_filter_card_sub t s (subset_refl X) h2
  unfold MGraph.excess
  rw [he, hc]

/-! ### Disjoint unions without crossing edges -/

/-- The no-crossing condition is symmetric. Proof idea: swap the roles of the two ends. -/
theorem short_noCross_symm (s : ShortState V E) {X Y : Finset V}
    (hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ X → y ∉ Y) :
    ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ Y → y ∉ X := by
  intro e he x hx y hy hxY hyX
  exact hno e he y hy x hx hyX hxY

-- proof of `short_union_compVerts` by claude-haiku (fallback, compile round 2)
/-- With no live edge between `X` and `Y`, a component of `s[X ∪ Y]` at `x ∈ X` is the
component of `s[X]`.
Proof idea: `⊇` by `short_compVerts_sub` (`Sub s s X` is trivial). `⊆`: `short_reach_map`
with `f = id`, `P := (· ∈ X)`: an `adjGraph (X ∪ Y)`-step from `a ∈ X` uses a live edge
with ends `s(a, b)`; `b ∉ Y` by `hno`, so `b ∈ X` and it is an `adjGraph X`-step. -/
theorem short_union_compVerts (s : ShortState V E) {X Y : Finset V}
    (hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ X → y ∉ Y)
    {x : V} (hx : x ∈ X) : s.toM.compVerts (X ∪ Y) x = s.toM.compVerts X x := by
  have mono : ∀ a b, (s.toM.adjGraph X).Adj a b → (s.toM.adjGraph (X ∪ Y)).Adj a b := by
    intro a b hab
    rw [short_adj_iff] at hab ⊢
    obtain ⟨ha, hb, hne, e, he, hends⟩ := hab
    exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb, hne, e, he, hends⟩
  have key : ∀ a b, a ∈ X → (s.toM.adjGraph (X ∪ Y)).Adj a b →
      b ∈ X ∧ (s.toM.adjGraph X).Adj a b := by
    intro a b ha hab
    rw [short_adj_iff] at hab ⊢
    obtain ⟨ha', hb', hne, e, he, hends⟩ := hab
    have hbX : b ∈ X := by
      by_contra hb
      have hbY : b ∈ Y := (Finset.mem_union.mp hb').resolve_left hb
      exact hno e he a (by rw [hends]; exact Sym2.mem_mk_left a b) b
        (by rw [hends]; exact Sym2.mem_mk_right a b) ha hbY
    exact ⟨hbX, ha, hbX, hne, e, he, hends⟩
  have hfwd : ∀ w, (s.toM.adjGraph (X ∪ Y)).Reachable x w →
      w ∈ X ∧ (s.toM.adjGraph X).Reachable x w := by
    intro w hw
    exact short_reach_map (s.toM.adjGraph (X ∪ Y)) (s.toM.adjGraph X) id (· ∈ X)
      (fun a b ha hab => by
        obtain ⟨hb, hadj⟩ := key a b ha hab
        exact ⟨hb, hadj.reachable⟩) hx hw
  have hbwd : ∀ w, (s.toM.adjGraph X).Reachable x w →
      (s.toM.adjGraph (X ∪ Y)).Reachable x w := by
    intro w hw
    exact (short_reach_map (s.toM.adjGraph X) (s.toM.adjGraph (X ∪ Y)) id (fun _ => True)
      (fun a b _ hab => ⟨trivial, (mono a b hab).reachable⟩) trivial hw).2
  ext w
  simp only [MGraph.compVerts, Finset.mem_filter]
  constructor
  · rintro ⟨-, hr⟩
    exact hfwd w hr
  · rintro ⟨hwX, hr⟩
    exact ⟨Finset.mem_union_left _ hwX, hbwd w hr⟩

-- proof of `short_union_inPi` by claude-haiku (fallback, compile round 1)
/-- A disjoint union without crossing edges of two graphs in `Π_r` is in `Π_r`.
Proof idea: for `x ∈ X`, the component and its edge set (`short_card_compEdges`) agree with
those of `s[X]` by `short_union_compVerts`; for `x ∈ Y` use `Finset.union_comm` and
`short_noCross_symm`. -/
theorem short_union_inPi (r : ℕ) (s : ShortState V E) {X Y : Finset V}
    (hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ X → y ∉ Y)
    (hX : s.toM.InPi r X) (hY : s.toM.InPi r Y) : s.toM.InPi r (X ∪ Y) := by
  have hno' : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ Y → y ∉ X :=
    fun e he x hx y hy hxY hyX => hno e he y hy x hx hyX hxY
  unfold MGraph.InPi at hX hY ⊢
  intro v hv
  rcases Finset.mem_union.mp hv with hvX | hvY
  · have hc : s.toM.compVerts (X ∪ Y) v = s.toM.compVerts X v :=
      short_union_compVerts s hno hvX
    have h := hX v hvX
    rw [short_compEdges_eq] at h
    rw [short_compEdges_eq, hc]
    exact h
  · have hc : s.toM.compVerts (X ∪ Y) v = s.toM.compVerts Y v := by
      rw [Finset.union_comm]
      exact short_union_compVerts s hno' hvY
    have h := hY v hvY
    rw [short_compEdges_eq] at h
    rw [short_compEdges_eq, hc]
    exact h

-- proof of `short_union_edgesIn_card` by claude-haiku (fallback, compile round 2)
/-- Edges of a disjoint union without crossing edges.
Proof idea: `short_card_edgesIn`; the filter for `X ∪ Y` is the disjoint union of the
filters for `X` and `Y` (`Finset.filter_or`, `Finset.card_union_of_disjoint`): an edge
inside `X ∪ Y` has all ends in `X` or all in `Y` by `hno` (take one end and compare);
it cannot be in both since `Disjoint X Y` and a `Sym2` has an element
(`Sym2.ind`/`Quot.ind`, `Sym2.mem_mk_left`). -/
theorem short_union_edgesIn_card (s : ShortState V E) {X Y : Finset V} (hXY : Disjoint X Y)
    (hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ X → y ∉ Y) :
    (s.toM.edgesIn (X ∪ Y)).card = (s.toM.edgesIn X).card + (s.toM.edgesIn Y).card := by
  have hne : ∀ z : Sym2 V, ∃ x, x ∈ z := by
    intro z
    induction z using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have hset : s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ X ∪ Y) =
      s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ X) ∪
        s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨he, hall⟩
      by_cases hX : ∀ x ∈ s.ends e, x ∈ X
      · exact Or.inl ⟨he, hX⟩
      · right
        refine ⟨he, fun x hx => ?_⟩
        rcases hall x hx with h | h
        · exfalso
          push_neg at hX
          obtain ⟨z, hz, hzX⟩ := hX
          rcases hall z hz with h' | h'
          · exact hzX h'
          · exact hno e he x hx z hz h h'
        · exact h
    · rintro (⟨he, hX⟩ | ⟨he, hY⟩)
      · exact ⟨he, fun x hx => Or.inl (hX x hx)⟩
      · exact ⟨he, fun x hx => Or.inr (hY x hx)⟩
  have hdisj : Disjoint (s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ X))
      (s.edges.filter (fun e => ∀ x ∈ s.ends e, x ∈ Y)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨x, hx⟩ := hne (s.ends e)
    exact Finset.disjoint_left.mp hXY (h1.2 x hx) (h2.2 x hx)
  rw [short_card_edgesIn, short_card_edgesIn, short_card_edgesIn, hset,
    Finset.card_union_of_disjoint hdisj]

-- proof of `short_union_numComp` by claude-haiku (fallback, compile round 1)
/-- Components of a disjoint union without crossing edges.
Proof idea: `short_numComp_eq`; `(X ∪ Y).image (compVerts (X ∪ Y))` is
`X.image (compVerts X) ∪ Y.image (compVerts Y)` (`Finset.image_union`,
`Finset.image_congr` with `short_union_compVerts` on each side), and the two images are
disjoint: a component of `s[X]` is a nonempty subset of `X`, one of `s[Y]` a nonempty
subset of `Y` (`short_compVerts_subset`, `short_mem_compVerts_self`). -/
theorem short_union_numComp (s : ShortState V E) {X Y : Finset V} (hXY : Disjoint X Y)
    (hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ X → y ∉ Y) :
    s.toM.numComp (X ∪ Y) = s.toM.numComp X + s.toM.numComp Y := by
  have hno' : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ Y → y ∉ X :=
    fun e he x hx y hy hxY hyX => hno e he y hy x hx hyX hxY
  have hX' : ∀ x ∈ X, s.toM.compVerts (X ∪ Y) x = s.toM.compVerts X x :=
    fun x hx => short_union_compVerts s hno hx
  have hY' : ∀ y ∈ Y, s.toM.compVerts (X ∪ Y) y = s.toM.compVerts Y y := fun y hy => by
    rw [Finset.union_comm]
    exact short_union_compVerts s hno' hy
  have himg : (X ∪ Y).image (s.toM.compVerts (X ∪ Y)) =
      X.image (s.toM.compVerts X) ∪ Y.image (s.toM.compVerts Y) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, (hX' x hx).symm⟩
      · exact Or.inr ⟨x, hx, (hY' x hx).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, Or.inl hx, hX' x hx⟩
      · exact ⟨x, Or.inr hx, hY' x hx⟩
  have hdisj : Disjoint (X.image (s.toM.compVerts X)) (Y.image (s.toM.compVerts Y)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hc2
    have hxself := short_mem_compVerts_self s.toM hx
    rw [← hyc] at hxself
    exact Finset.disjoint_left.mp hXY hx (short_compVerts_subset s.toM Y y hxself)
  rw [short_numComp_eq, short_numComp_eq, short_numComp_eq, himg,
    Finset.card_union_of_disjoint hdisj]

-- proof of `short_union_excess` by claude-haiku (fallback, compile round 1)
/-- Excess of a disjoint union without crossing edges.
Proof idea: unfold `MGraph.excess`; `short_union_edgesIn_card`, `short_union_numComp`,
`Finset.card_union_of_disjoint`; `push_cast; ring`. -/
theorem short_union_excess (s : ShortState V E) {X Y : Finset V} (hXY : Disjoint X Y)
    (hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ X → y ∉ Y) :
    s.toM.excess (X ∪ Y) = s.toM.excess X + s.toM.excess Y := by
  unfold MGraph.excess
  rw [short_union_edgesIn_card s hXY hno, short_union_numComp s hXY hno,
    Finset.card_union_of_disjoint hXY]
  push_cast
  ring

/-! ### Contraction of a non-loop edge -/

-- proof of `short_contract_adj_fwd` by claude-haiku (fallback, compile round 2)
/-- An `s[X]`-adjacency becomes reachability in the contracted graph `t[X \ {v}]`,
`t = s.contract u v e`, after renaming `v ↦ u`.
Proof idea: let `f x = if x = v then u else x`. The adjacency is via a live edge `e''`
with ends `s(a, b)`, `a, b ∈ X`, `a ≠ b` (`short_adj_iff`). If `f a = f b`, use `refl`.
Otherwise `e'' ≠ e` (the ends of `e` are `u, v`, which both map to `u`), so `e''` is a
live edge of `t` with ends `Sym2.map f s(a, b) = s(f a, f b)` (`Sym2.map_pair_eq`), and
`f a, f b ∈ X.erase v` (`u ∈ X`, `u ≠ v`); so they are adjacent in `t[X.erase v]`. -/
theorem short_contract_adj_fwd (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) {a b : V}
    (hab : (s.toM.adjGraph X).Adj a b) :
    ((s.contract u v e).toM.adjGraph (X.erase v)).Reachable
      (if a = v then u else a) (if b = v then u else b) := by
  have hmap : ∀ x ∈ X, (if x = v then u else x) ∈ X.erase v := by
    intro x hx
    by_cases hxv : x = v
    · rw [if_pos hxv]
      exact Finset.mem_erase.mpr ⟨huv, hu⟩
    · rw [if_neg hxv]
      exact Finset.mem_erase.mpr ⟨hxv, hx⟩
  rw [short_adj_iff] at hab
  obtain ⟨ha, hb, _, e'', he'', hends''⟩ := hab
  by_cases hfeq : (if a = v then u else a) = (if b = v then u else b)
  · rw [hfeq]
  · by_cases he : e'' = e
    · subst he
      rcases Sym2.eq_iff.mp (hends''.symm.trans hends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso
        exact hfeq (by simp)
      · exfalso
        exact hfeq (by simp)
    · apply SimpleGraph.Adj.reachable
      rw [short_adj_iff]
      refine ⟨hmap a ha, hmap b hb, hfeq, e'', Finset.mem_erase.mpr ⟨he, he''⟩, ?_⟩
      show Sym2.map (fun x => if x = v then u else x) (s.ends e'') = _
      rw [hends'', Sym2.map_mk]

-- proof of `short_contract_adj_bwd` by claude-haiku (fallback, compile round 2)
/-- A `t[X \ {v}]`-adjacency, `t = s.contract u v e`, gives reachability in `s[X]`.
Proof idea: the adjacency uses a live edge `e' ≠ e` of `s` with
`Sym2.map f (s.ends e') = s(a, b)`, `a ≠ b`, `a, b ∈ X.erase v`. Write
`s.ends e' = s(a', b')` (`Sym2.ind`); then `{f a', f b'} = {a, b}`, and each preimage is
either the vertex itself or `v` (only when the image is `u`). So `a'` is `a` or (`a = u`
and `a' = v`), likewise `b'`; `a' ≠ b'`; `a', b' ∈ X`; `s`-adjacency `a' ~ b'` via `e'`,
and `u ~ v` via `e` (in `X`, `u ≠ v`). Chain `a ~* a' ~ b' ~* b`. -/
theorem short_contract_adj_bwd (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X)
    {a b : V} (hab : ((s.contract u v e).toM.adjGraph (X.erase v)).Adj a b) :
    (s.toM.adjGraph X).Reachable a b := by
  have hadjUV : (s.toM.adjGraph X).Adj u v := by
    rw [short_adj_iff]
    exact ⟨hu, hv, huv, e, he, hends⟩
  have hreach : ∀ p, p ∈ X → (s.toM.adjGraph X).Reachable (if p = v then u else p) p := by
    intro p hp
    by_cases hpv : p = v
    · rw [if_pos hpv, hpv]
      exact hadjUV.reachable
    · rw [if_neg hpv]
  rw [short_adj_iff] at hab
  obtain ⟨ha', hb', hne, e', he', hends'⟩ := hab
  have he'' : e' ∈ s.edges.erase e := he'
  have hmemE : e' ∈ s.edges := Finset.mem_of_mem_erase he''
  have ha : a ∈ X := Finset.mem_of_mem_erase ha'
  have hb : b ∈ X := Finset.mem_of_mem_erase hb'
  have hmap : Sym2.map (fun x => if x = v then u else x) (s.ends e') = s(a, b) := hends'
  have hex : ∀ z : Sym2 V, ∃ p q, z = s(p, q) := by
    intro z
    induction z using Sym2.ind with
    | _ p q => exact ⟨p, q, rfl⟩
  obtain ⟨p, q, hz⟩ := hex (s.ends e')
  rw [hz, Sym2.map_mk] at hmap
  have key : ∀ p q, s.ends e' = s(p, q) → (if p = v then u else p) = a →
      (if q = v then u else q) = b → (s.toM.adjGraph X).Reachable a b := by
    intro p q hz' hpa hqb
    have hpX : p ∈ X := by
      by_cases hpv : p = v
      · rw [hpv]
        exact hv
      · rw [if_neg hpv] at hpa
        rw [hpa]
        exact ha
    have hqX : q ∈ X := by
      by_cases hqv : q = v
      · rw [hqv]
        exact hv
      · rw [if_neg hqv] at hqb
        rw [hqb]
        exact hb
    have hpq : p ≠ q := by
      intro h
      apply hne
      rw [← hpa, ← hqb, h]
    have hadj : (s.toM.adjGraph X).Adj p q := by
      rw [short_adj_iff]
      exact ⟨hpX, hqX, hpq, e', hmemE, hz'⟩
    have h1 := hreach p hpX
    have h2 := hreach q hqX
    rw [hpa] at h1
    rw [hqb] at h2
    exact h1.trans (hadj.reachable.trans h2.symm)
  rcases Sym2.eq_iff.mp hmap with ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩
  · exact key p q hz hpa hqb
  · exact key q p (hz.trans Sym2.eq_swap) hqa hpb

-- proof of `short_contract_uv_comp` by claude-haiku (fallback, compile round 1)
/-- `u` and `v` are in the same components of `s[X]` (they are joined by `e`).
Proof idea: `u ~ v` in `s.toM.adjGraph X` via `e` (`short_adj_iff`); use
`inPi_zero_mono_mem_compVerts` and `Reachable.trans` with `Adj.reachable` (and `symm`). -/
theorem short_contract_uv_comp (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X)
    (x : V) : u ∈ s.toM.compVerts X x ↔ v ∈ s.toM.compVerts X x := by
  have hadj : (s.toM.adjGraph X).Adj u v := by
    rw [short_adj_iff]
    exact ⟨hu, hv, huv, e, he, hends⟩
  have huv_r : (s.toM.adjGraph X).Reachable u v := hadj.reachable
  simp only [MGraph.compVerts, Finset.mem_filter]
  constructor
  · rintro ⟨-, hr⟩
    exact ⟨hv, hr.trans huv_r⟩
  · rintro ⟨-, hr⟩
    exact ⟨hu, hr.trans huv_r.symm⟩

-- proof of `short_contract_compVerts` by claude-haiku (fallback, compile round 1)
/-- Components after contraction: for `x ∈ X \ {v}`, the component of `t[X \ {v}]` at `x`
is the component of `s[X]` at `x` without `v`.
Proof idea: `ext w`. `⊆`: `short_reach_map` (`f = id`) with `short_contract_adj_bwd`.
`⊇` for `w ≠ v`: `short_reach_map` with `f x = if x = v then u else x`,
`P := (· ∈ X)` and `short_contract_adj_fwd`; `f x = x`, `f w = w`. -/
theorem short_contract_compVerts (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X)
    {x : V} (hx : x ∈ X.erase v) :
    (s.contract u v e).toM.compVerts (X.erase v) x = (s.toM.compVerts X x).erase v := by
  have hxv : x ≠ v := Finset.ne_of_mem_erase hx
  ext w
  simp only [MGraph.compVerts, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hwv, hwX⟩, hr⟩
    have hr2 : (s.toM.adjGraph X).Reachable x w :=
      (short_reach_map ((s.contract u v e).toM.adjGraph (X.erase v)) (s.toM.adjGraph X) id
        (fun _ => True) (fun a b _ hab => ⟨trivial, short_contract_adj_bwd s huv he hends hu hv hab⟩)
        trivial hr).2
    exact ⟨hwv, hwX, hr2⟩
  · rintro ⟨hwv, hwX, hr⟩
    have hr2 : ((s.contract u v e).toM.adjGraph (X.erase v)).Reachable
        (if x = v then u else x) (if w = v then u else w) :=
      (short_reach_map (s.toM.adjGraph X) ((s.contract u v e).toM.adjGraph (X.erase v))
        (fun z => if z = v then u else z) (fun _ => True)
        (fun a b _ hab => ⟨trivial, short_contract_adj_fwd s huv hends hu hab⟩) trivial hr).2
    rw [if_neg hxv, if_neg hwv] at hr2
    exact ⟨⟨hwv, hwX⟩, hr2⟩

-- proof of `short_contract_compEdges_in` by claude-haiku (fallback, compile round 5)
/-- Component edges after contraction, component containing `u, v`: one edge (`e`) fewer.
Proof idea: `short_card_compEdges` on both sides and `short_contract_compVerts`. With
`C = s.toM.compVerts X x ∋ u, v` (`short_contract_uv_comp`) and `f x = if x = v then u
else x`: for `e' ∈ s.edges.erase e`, `∀ y ∈ Sym2.map f (s.ends e'), y ∈ C.erase v` iff
`∀ y ∈ s.ends e', y ∈ C` (`Sym2.mem_map`; `f` maps `C` into `C.erase v` and
`f y ∈ C.erase v → y ∈ C`). So the `t`-filter is the `s`-filter erased at `e`
(`Finset.filter_erase`), and `e` is in the `s`-filter; `Finset.card_erase_add_one`. -/
theorem short_contract_compEdges_in (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X)
    {x : V} (hx : x ∈ X.erase v) (hux : u ∈ s.toM.compVerts X x) :
    ((s.contract u v e).toM.compEdges (X.erase v) x).card + 1 = (s.toM.compEdges X x).card := by
  have hCv : v ∈ s.toM.compVerts X x := (short_contract_uv_comp s huv he hends hu hv x).mp hux
  have hcomp : (s.contract u v e).toM.compVerts (X.erase v) x = (s.toM.compVerts X x).erase v :=
    short_contract_compVerts s huv he hends hu hv hx
  have hPs_e : ∀ y ∈ s.ends e, y ∈ s.toM.compVerts X x := by
    rw [hends]
    intro y hy
    rcases Sym2.mem_iff.mp hy with h | h
    · rw [h]
      exact hux
    · rw [h]
      exact hCv
  have hiff : ∀ e', e' ≠ e →
      ((∀ y ∈ Sym2.map (fun z => if z = v then u else z) (s.ends e'),
          y ∈ (s.toM.compVerts X x).erase v) ↔
        (∀ y ∈ s.ends e', y ∈ s.toM.compVerts X x)) := by
    intro e' _
    constructor
    · intro hP y hy
      by_cases hyv : y = v
      · rw [hyv]
        exact hCv
      · have h1 := hP (if y = v then u else y) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)
        rw [if_neg hyv] at h1
        exact Finset.mem_of_mem_erase h1
    · intro hP y hy
      obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.mp hy
      rw [Finset.mem_erase]
      by_cases hzv : z = v
      · rw [if_pos hzv]
        exact ⟨huv, hux⟩
      · rw [if_neg hzv]
        exact ⟨hzv, hP z hz⟩
  have hmain : ((s.edges.erase e).filter (fun e' =>
        ∀ y ∈ Sym2.map (fun z => if z = v then u else z) (s.ends e'),
          y ∈ (s.toM.compVerts X x).erase v)).card + 1 =
      (s.edges.filter (fun e' => ∀ y ∈ s.ends e', y ∈ s.toM.compVerts X x)).card := by
    have hset : (s.edges.erase e).filter (fun e' =>
          ∀ y ∈ Sym2.map (fun z => if z = v then u else z) (s.ends e'),
            y ∈ (s.toM.compVerts X x).erase v) =
        (s.edges.filter (fun e' => ∀ y ∈ s.ends e', y ∈ s.toM.compVerts X x)).erase e := by
      ext e'
      constructor
      · intro h
        obtain ⟨h1, hP⟩ := Finset.mem_filter.mp h
        obtain ⟨hne, he'⟩ := Finset.mem_erase.mp h1
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨he', (hiff e' hne).mp hP⟩⟩
      · intro h
        obtain ⟨hne, h2⟩ := Finset.mem_erase.mp h
        obtain ⟨he', hP⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, he'⟩, (hiff e' hne).mpr hP⟩
    rw [hset]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hPs_e⟩)
  rw [short_compEdges_eq, short_compEdges_eq, hcomp, short_card_edgesIn, short_card_edgesIn]
  convert hmain using 3
  ext e'
  first
  | (simp only [Finset.mem_filter, ShortState.contract]; done)
  | (simp [ShortState.contract, Finset.mem_filter, Finset.mem_erase])
  | (constructor <;> intro h <;> simpa [ShortState.contract] using h)

-- proof of `short_contract_compEdges_out` by claude-haiku (fallback, compile round 4)
/-- Component edges after contraction, other components: unchanged.
Proof idea: `short_card_compEdges`, `short_contract_compVerts`; here `u, v ∉ C`
(`short_contract_uv_comp`), so `C.erase v = C`. For `e' ∈ s.edges.erase e` with mapped ends
in `C`, no end is `v` (it would map to `u ∉ C`), so the ends are unchanged
(`short_map_eq_self`); for `e' ∈ s.edges` with ends in `C`, `e' ≠ e` (`v ∈ s.ends e`,
`v ∉ C`). So the two filters are equal. -/
theorem short_contract_compEdges_out (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X)
    {x : V} (hx : x ∈ X.erase v) (hux : u ∉ s.toM.compVerts X x) :
    ((s.contract u v e).toM.compEdges (X.erase v) x).card = (s.toM.compEdges X x).card := by
  have hvC : v ∉ s.toM.compVerts X x := fun h =>
    hux ((short_contract_uv_comp s huv he hends hu hv x).mpr h)
  have hcomp : (s.contract u v e).toM.compVerts (X.erase v) x = s.toM.compVerts X x := by
    rw [short_contract_compVerts s huv he hends hu hv hx, Finset.erase_eq_self.mpr hvC]
  have hPs_ne : ∀ e', (∀ y ∈ s.ends e', y ∈ s.toM.compVerts X x) → e' ≠ e := by
    intro e' hP hne
    rw [hne, hends] at hP
    exact hvC (hP v (Sym2.mem_mk_right u v))
  have hiff : ∀ e', ((∀ y ∈ Sym2.map (fun z => if z = v then u else z) (s.ends e'),
          y ∈ s.toM.compVerts X x) ↔
        (∀ y ∈ s.ends e', y ∈ s.toM.compVerts X x)) := by
    intro e'
    constructor
    · intro hP y hy
      by_cases hyv : y = v
      · have h1 := hP (if y = v then u else y) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)
        rw [if_pos hyv] at h1
        exact absurd h1 hux
      · have h1 := hP (if y = v then u else y) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)
        rw [if_neg hyv] at h1
        exact h1
    · intro hP y hy
      obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.mp hy
      by_cases hzv : z = v
      · exfalso
        have h2 := hP z hz
        rw [hzv] at h2
        exact hvC h2
      · rw [if_neg hzv]
        exact hP z hz
  rw [short_compEdges_eq, short_compEdges_eq, hcomp, short_card_edgesIn, short_card_edgesIn]
  refine congrArg Finset.card ?_
  apply Finset.ext
  intro e'
  constructor
  · intro h
    obtain ⟨h1, hP⟩ := (@Finset.mem_filter _ _ _ _ _).mp h
    obtain ⟨_, he'⟩ := Finset.mem_erase.mp h1
    exact (@Finset.mem_filter _ _ _ _ _).mpr ⟨he', (hiff e').mp hP⟩
  · intro h
    obtain ⟨he', hP⟩ := (@Finset.mem_filter _ _ _ _ _).mp h
    exact (@Finset.mem_filter _ _ _ _ _).mpr
      ⟨Finset.mem_erase.mpr ⟨hPs_ne e' hP, he'⟩, (hiff e').mpr hP⟩

-- proof of `short_contract_edgesIn` by claude-haiku (fallback, compile round 1)
/-- Induced edges after contraction: one fewer.
Proof idea: `short_card_edgesIn` on both sides. For `e' ∈ s.edges.erase e`, mapped ends
lie in `X.erase v` iff the ends lie in `X` (as in `short_contract_compEdges_in`, with `X`
in place of `C`); so the `t`-filter is the `s`-filter erased at `e`, and `e` is in the
`s`-filter. -/
theorem short_contract_edgesIn (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X) :
    ((s.contract u v e).toM.edgesIn (X.erase v)).card + 1 = (s.toM.edgesIn X).card := by
  have hPs_e : ∀ y ∈ s.ends e, y ∈ X := by
    rw [hends]
    intro y hy
    rcases Sym2.mem_iff.mp hy with h | h
    · rw [h]
      exact hu
    · rw [h]
      exact hv
  have hiff : ∀ e', ((∀ y ∈ Sym2.map (fun z => if z = v then u else z) (s.ends e'),
          y ∈ X.erase v) ↔
        (∀ y ∈ s.ends e', y ∈ X)) := by
    intro e'
    constructor
    · intro hP y hy
      by_cases hyv : y = v
      · rw [hyv]
        exact hv
      · have h1 := hP (if y = v then u else y) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)
        rw [if_neg hyv] at h1
        exact Finset.mem_of_mem_erase h1
    · intro hP y hy
      obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.mp hy
      rw [Finset.mem_erase]
      by_cases hzv : z = v
      · rw [if_pos hzv]
        exact ⟨huv, hu⟩
      · rw [if_neg hzv]
        exact ⟨hzv, hP z hz⟩
  have hmain : ((s.edges.erase e).filter (fun e' =>
        ∀ y ∈ Sym2.map (fun z => if z = v then u else z) (s.ends e'), y ∈ X.erase v)).card + 1 =
      (s.edges.filter (fun e' => ∀ y ∈ s.ends e', y ∈ X)).card := by
    have hset : (s.edges.erase e).filter (fun e' =>
          ∀ y ∈ Sym2.map (fun z => if z = v then u else z) (s.ends e'), y ∈ X.erase v) =
        (s.edges.filter (fun e' => ∀ y ∈ s.ends e', y ∈ X)).erase e := by
      apply Finset.ext
      intro e'
      constructor
      · intro h
        obtain ⟨h1, hP⟩ := Finset.mem_filter.mp h
        obtain ⟨hne, he'⟩ := Finset.mem_erase.mp h1
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨he', (hiff e').mp hP⟩⟩
      · intro h
        obtain ⟨hne, h2⟩ := Finset.mem_erase.mp h
        obtain ⟨he', hP⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, he'⟩, (hiff e').mpr hP⟩
    rw [hset]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hPs_e⟩)
  rw [short_card_edgesIn, short_card_edgesIn]
  convert hmain using 3
  apply Finset.ext
  intro e'
  constructor
  · intro h
    obtain ⟨h1, hP⟩ := (@Finset.mem_filter _ _ _ _ _).mp h
    exact Finset.mem_filter.mpr ⟨h1, hP⟩
  · intro h
    obtain ⟨h1, hP⟩ := Finset.mem_filter.mp h
    exact (@Finset.mem_filter _ _ _ _ _).mpr ⟨h1, hP⟩

-- proof of `short_contract_numComp` by claude-haiku (fallback, compile round 1)
/-- The number of components is unchanged by contraction.
Proof idea: `short_numComp_eq` on both sides. By `short_contract_compVerts`,
`(X.erase v).image (t-components) = (X.erase v).image (fun x => (s.toM.compVerts X x).erase v)`
(`Finset.image_congr`). `X.image (s.toM.compVerts X) = (X.erase v).image (s.toM.compVerts X)`
since the component of `v` is the component of `u ∈ X.erase v`
(`short_compVerts_eq_of_mem`, `short_contract_uv_comp`). Finally `· .erase v` is injective
on components of vertices of `X.erase v`: they are disjoint or equal, and each still
contains a vertex `≠ v` (`card_image_of_injOn`, `Finset.image_image`). -/
theorem short_contract_numComp (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X) :
    (s.contract u v e).toM.numComp (X.erase v) = s.toM.numComp X := by
  have hvu : v ∈ s.toM.compVerts X u :=
    (short_contract_uv_comp s huv he hends hu hv u).mp (short_mem_compVerts_self s.toM hu)
  have hT : (X.erase v).image ((s.contract u v e).toM.compVerts (X.erase v)) =
      ((X.erase v).image (s.toM.compVerts X)).image (fun c => c.erase v) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact short_contract_compVerts s huv he hends hu hv hx
  have hX : X.image (s.toM.compVerts X) = (X.erase v).image (s.toM.compVerts X) := by
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · refine ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, ?_⟩
        rw [hxv]
        exact (short_compVerts_eq_of_mem s.toM hvu).symm
      · exact ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_of_mem_erase hx, rfl⟩
  rw [short_numComp_eq, short_numComp_eq, hT, hX, Finset.card_image_of_injOn]
  intro c1 hc1 c2 hc2 heq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc1)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc2)
  have heq' : (s.toM.compVerts X x).erase v = (s.toM.compVerts X y).erase v := heq
  have hxC : x ∈ s.toM.compVerts X y := by
    have h1 : x ∈ (s.toM.compVerts X x).erase v :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
        short_mem_compVerts_self s.toM (Finset.mem_erase.mp hx).2⟩
    rw [heq'] at h1
    exact Finset.mem_of_mem_erase h1
  exact short_compVerts_eq_of_mem s.toM hxC

-- proof of `short_contract_inPi` by claude-haiku (fallback, compile round 2)
/-- Contraction of a non-loop edge keeps membership in `Π_r`.
Proof idea: `→`: for `y ∈ X`, if `y = v` use the component of `u` instead
(`short_compVerts_eq_of_mem`; components and their edges agree); for `y ≠ v`, the
`t`-component has one vertex fewer and one edge fewer (if it contains `u`) or the same
counts (`short_contract_compVerts`, `Finset.card_erase_of_mem`,
`short_contract_compEdges_in`/`_out`, `short_contract_uv_comp`); `omega`.
`←`: the same equalities for `y ∈ X.erase v`. -/
theorem short_contract_inPi (r : ℕ) (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X) :
    (s.contract u v e).toM.InPi r (X.erase v) ↔ s.toM.InPi r X := by
  have key : ∀ y ∈ X.erase v,
      ((s.contract u v e).toM.compEdges (X.erase v) y).card + 1 ≤
          ((s.contract u v e).toM.compVerts (X.erase v) y).card + r ↔
        (s.toM.compEdges X y).card + 1 ≤ (s.toM.compVerts X y).card + r := by
    intro y hy
    rw [short_contract_compVerts s huv he hends hu hv hy]
    by_cases hu' : u ∈ s.toM.compVerts X y
    · have h1 := short_contract_compEdges_in s huv he hends hu hv hy hu'
      have hvC : v ∈ s.toM.compVerts X y :=
        (short_contract_uv_comp s huv he hends hu hv y).mp hu'
      have h2 := Finset.card_erase_add_one hvC
      constructor <;> intro h <;> omega
    · have h1 := short_contract_compEdges_out s huv he hends hu hv hy hu'
      have hvC : v ∉ s.toM.compVerts X y := fun h =>
        hu' ((short_contract_uv_comp s huv he hends hu hv y).mpr h)
      rw [Finset.erase_eq_self.mpr hvC, h1]
  have hvu : v ∈ s.toM.compVerts X u :=
    (short_contract_uv_comp s huv he hends hu hv u).mp (short_mem_compVerts_self s.toM hu)
  have hu_mem : u ∈ X.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
  constructor
  · intro hT
    unfold MGraph.InPi at hT ⊢
    intro y hy
    by_cases hyv : y = v
    · have hcomp : s.toM.compVerts X u = s.toM.compVerts X v :=
        (short_compVerts_eq_of_mem s.toM hvu).symm
      have e1 : (s.toM.compEdges X y).card = (s.toM.compEdges X u).card := by
        rw [hyv, short_compEdges_eq, short_compEdges_eq, hcomp]
      have e2 : (s.toM.compVerts X y).card = (s.toM.compVerts X u).card := by
        rw [hyv, hcomp]
      rw [e1, e2]
      exact (key u hu_mem).mp (hT u hu_mem)
    · exact (key y (Finset.mem_erase.mpr ⟨hyv, hy⟩)).mp
        (hT y (Finset.mem_erase.mpr ⟨hyv, hy⟩))
  · intro hS
    unfold MGraph.InPi at hS ⊢
    intro y hy
    exact (key y hy).mpr (hS y (Finset.mem_of_mem_erase hy))

-- proof of `short_contract_excess` by claude-haiku (fallback, compile round 1)
/-- Contraction of a non-loop edge keeps the excess.
Proof idea: unfold `MGraph.excess`; `short_contract_edgesIn`, `short_contract_numComp`,
`Finset.card_erase_of_mem hv`; `omega`/`push_cast; ring` (note `1 ≤ X.card`). -/
theorem short_contract_excess (s : ShortState V E) {u v : V} {e : E} (huv : u ≠ v)
    (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) {X : Finset V} (hu : u ∈ X) (hv : v ∈ X) :
    (s.contract u v e).toM.excess (X.erase v) = s.toM.excess X := by
  unfold MGraph.excess
  rw [short_contract_numComp s huv he hends hu hv]
  have hE' : (((s.contract u v e).toM.edgesIn (X.erase v)).card : ℤ) + 1 =
      ((s.toM.edgesIn X).card : ℤ) := by
    exact_mod_cast short_contract_edgesIn s huv he hends hu hv
  have hC' : ((X.erase v).card : ℤ) + 1 = (X.card : ℤ) := by
    exact_mod_cast Finset.card_erase_add_one hv
  linarith

-- proof of `short_contract_sub_s` by claude-haiku (fallback, compile round 1)
/-- Away from `v`, a live edge of `s` is a live edge of `s.contract u v e` with the same ends
(`Sub s (s.contract u v e) Y` when `v ∉ Y`).
Proof idea: an `s`-edge `e'` with ends in `Y` has `v ∉ s.ends e'`, so `e' ≠ e`
(`v ∈ s.ends e` from `hends`), `e' ∈ s.edges.erase e`, and the mapped ends equal the ends
(`short_map_eq_self`). Unfold `contract`. -/
theorem short_contract_sub_s (s : ShortState V E) {u v : V} {e : E}
    (hends : s.ends e = s(u, v)) {Y : Finset V} (hvY : v ∉ Y) :
    ∀ e' ∈ s.edges, (∀ x ∈ s.ends e', x ∈ Y) →
      e' ∈ (s.contract u v e).edges ∧ (s.contract u v e).ends e' = s.ends e' := by
  intro e' he' hY
  have hne : e' ≠ e := by
    intro h
    apply hvY
    apply hY v
    rw [h, hends]
    exact Sym2.mem_mk_right u v
  refine ⟨Finset.mem_erase.mpr ⟨hne, he'⟩, ?_⟩
  exact short_map_eq_self u v (s.ends e') (fun hm => hvY (hY v hm))

-- proof of `short_contract_sub_t` by claude-haiku (fallback, compile round 1)
/-- Away from `u` and `v`, a live edge of `s.contract u v e` is a live edge of `s` with the
same ends (`Sub (s.contract u v e) s Y` when `u, v ∉ Y`).
Proof idea: `e' ∈ s.edges.erase e ⊆ s.edges`. If `v ∈ s.ends e'`, then
`u ∈ Sym2.map f (s.ends e')` (`Sym2.mem_map`), which lies in `Y`; contradiction. So
`v ∉ s.ends e'` and `short_map_eq_self`. -/
theorem short_contract_sub_t (s : ShortState V E) (u v : V) (e : E) {Y : Finset V}
    (huY : u ∉ Y) (hvY : v ∉ Y) :
    ∀ e' ∈ (s.contract u v e).edges, (∀ x ∈ (s.contract u v e).ends e', x ∈ Y) →
      e' ∈ s.edges ∧ s.ends e' = (s.contract u v e).ends e' := by
  intro e' he' hY
  have he2 : e' ∈ s.edges.erase e := he'
  have hvnot : v ∉ s.ends e' := by
    intro hm
    apply huY
    apply hY u
    exact Sym2.mem_map.mpr ⟨v, hm, by simp⟩
  refine ⟨Finset.mem_of_mem_erase he2, ?_⟩
  exact (short_map_eq_self u v (s.ends e') hvnot).symm

/-! ### Adding a vertex of degree at most one -/

-- proof of `short_singleton` by claude-haiku (fallback, compile round 1)
/-- A single vertex without a loop forms a graph in `Π_r` with excess `0`.
Proof idea: `edgesIn {v} = ∅` (an edge with all ends equal to `v` is excluded by `hno`;
`short_card_edgesIn`, `Finset.card_eq_zero`, `Finset.filter_eq_empty_iff`); its only
component is `{v}` (`short_compVerts_subset`, `short_mem_compVerts_self`), with no edges
(`short_compEdges_eq`), so `0 + 1 ≤ 1 + r`; `numComp {v} = 1` (`short_numComp_eq`:
the image of `{v}` is a singleton). -/
theorem short_singleton (r : ℕ) (s : ShortState V E) (v : V)
    (hno : ∀ e ∈ s.edges, ¬ ∀ y ∈ s.ends e, y = v) :
    s.toM.InPi r {v} ∧ s.toM.excess {v} = 0 := by
  have hE0 : (s.toM.edgesIn {v}).card = 0 := by
    rw [short_card_edgesIn, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro e' hmem
    obtain ⟨he', hP⟩ := (@Finset.mem_filter _ _ _ _ _).mp hmem
    exact hno e' he' (fun y hy => Finset.mem_singleton.mp (hP y hy))
  have hcompV : s.toM.compVerts {v} v = {v} := by
    have hsub : s.toM.compVerts {v} v ⊆ {v} := short_compVerts_subset s.toM {v} v
    have hmem : v ∈ s.toM.compVerts {v} v :=
      short_mem_compVerts_self s.toM (Finset.mem_singleton_self v)
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
  have hnumC : s.toM.numComp {v} = 1 := by
    rw [short_numComp_eq, Finset.image_singleton, hcompV, Finset.card_singleton]
  have hpi : s.toM.InPi r {v} := by
    unfold MGraph.InPi
    intro w hw
    have hw' : w = v := Finset.mem_singleton.mp hw
    rw [hw', short_compEdges_eq, hcompV, hE0, Finset.card_singleton]
    omega
  refine ⟨hpi, ?_⟩
  unfold MGraph.excess
  simp [hE0, hnumC]

-- proof of `short_pendant_isolated` by claude-haiku (fallback, compile round 1)
/-- Adding an isolated vertex keeps `Π_r` membership and excess.
Proof idea: `insert v X = {v} ∪ X` (`Finset.insert_eq`). No live edge crosses between `{v}`
and `X` (such an edge has all ends in `insert v X` and contains `v`; `Sym2.mem_and_mem_iff`
is not needed: use `hiso` directly) and none lies inside `{v}`. Then `short_union_inPi`,
`short_union_excess` with `short_singleton`; the converse `Π_r` direction is
`short_inPi_sub r s s (Finset.subset_insert _ _)` (trivial `Sub s s`). -/
theorem short_pendant_isolated (r : ℕ) (s : ShortState V E) {X : Finset V} {v : V}
    (hvX : v ∉ X)
    (hiso : ∀ e ∈ s.edges, (∀ y ∈ s.ends e, y ∈ insert v X) → v ∉ s.ends e) :
    (s.toM.InPi r (insert v X) ↔ s.toM.InPi r X) ∧
      s.toM.excess (insert v X) = s.toM.excess X := by
  have hex : ∀ z : Sym2 V, ∃ p q, z = s(p, q) := by
    intro z
    induction z using Sym2.ind with
    | _ p q => exact ⟨p, q, rfl⟩
  have hno' : ∀ e ∈ s.edges, ¬ ∀ y ∈ s.ends e, y = v := by
    intro e he hall
    obtain ⟨p, q, hz⟩ := hex (s.ends e)
    have hp : p = v := hall p (by rw [hz]; exact Sym2.mem_mk_left p q)
    have hvE : v ∈ s.ends e := by
      rw [hz, ← hp]
      exact Sym2.mem_mk_left p q
    exact hiso e he (fun y hy => by
      rw [hall y hy]
      exact Finset.mem_insert_self v X) hvE
  have hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e, x ∈ ({v} : Finset V) → y ∉ X := by
    intro e he x hx y hy hxv hyX
    have hxe : x = v := Finset.mem_singleton.mp hxv
    rw [hxe] at hx
    have hyv : y ≠ v := by
      rintro rfl
      exact hvX hyX
    have hz : s.ends e = s(v, y) := (Sym2.mem_and_mem_iff (Ne.symm hyv)).mp ⟨hx, hy⟩
    have hall : ∀ w ∈ s.ends e, w ∈ insert v X := by
      intro w hw
      rw [hz] at hw
      rcases Sym2.mem_iff.mp hw with h | h
      · rw [h]
        exact Finset.mem_insert_self v X
      · rw [h]
        exact Finset.mem_insert_of_mem hyX
    exact hiso e he hall hx
  obtain ⟨hpi1, hex1⟩ := short_singleton r s v hno'
  have hdisj : Disjoint ({v} : Finset V) X := Finset.disjoint_singleton_left.mpr hvX
  rw [Finset.insert_eq]
  refine ⟨⟨fun h => short_inPi_sub r s s (fun x hx => Finset.mem_union_right _ hx)
      (fun e he _ => ⟨he, rfl⟩) h, fun h => short_union_inPi r s hno hpi1 h⟩, ?_⟩
  rw [short_union_excess s hdisj hno, hex1, zero_add]

-- proof of `short_pendant_transfer` by claude-haiku (fallback, compile round 1)
/-- With `e0` the only live edge inside `insert v X` at `v`, contracting `e0`
(`s.contract x v e0`) gives the same graph as `s` on `X`.
Proof idea: (1) `Sub (s.contract x v e0) s X`: an edge `e' ∈ s.edges.erase e0` with mapped
ends in `X` has all ends in `insert v X` (`Sym2.mem_map`); if `v ∈ s.ends e'`, then
`e' = e0` by `huniq`, contradiction; so `short_map_eq_self`. (2) `Sub s (…) X`:
`short_contract_sub_s` with `v ∉ X`. -/
theorem short_pendant_transfer (s : ShortState V E) {X : Finset V} {v x : V} {e0 : E}
    (hvX : v ∉ X) (hends : s.ends e0 = s(x, v))
    (huniq : ∀ e ∈ s.edges, (∀ y ∈ s.ends e, y ∈ insert v X) → v ∈ s.ends e → e = e0) :
    (∀ e' ∈ (s.contract x v e0).edges, (∀ y ∈ (s.contract x v e0).ends e', y ∈ X) →
        e' ∈ s.edges ∧ s.ends e' = (s.contract x v e0).ends e') ∧
      (∀ e' ∈ s.edges, (∀ y ∈ s.ends e', y ∈ X) →
        e' ∈ (s.contract x v e0).edges ∧ (s.contract x v e0).ends e' = s.ends e') := by
  constructor
  · intro e' he' hY
    have he2 : e' ∈ s.edges.erase e0 := he'
    have hne : e' ≠ e0 := Finset.ne_of_mem_erase he2
    have hes : e' ∈ s.edges := Finset.mem_of_mem_erase he2
    have hvnot : v ∉ s.ends e' := by
      intro hm
      apply hne
      refine huniq e' hes (fun y hy => ?_) hm
      by_cases hyv : y = v
      · rw [hyv]
        exact Finset.mem_insert_self v X
      · have h1 := hY (if y = v then x else y) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)
        rw [if_neg hyv] at h1
        exact Finset.mem_insert_of_mem h1
    exact ⟨hes, (short_map_eq_self x v (s.ends e') hvnot).symm⟩
  · exact short_contract_sub_s s hends hvX

-- proof of `short_pendant_edge` by claude-haiku (fallback, compile round 1)
/-- Adding a pendant vertex (one non-loop edge to `X`) keeps `Π_r` membership and excess.
Proof idea: `x ≠ v` (`x ∈ X`, `v ∉ X`). Apply `short_contract_inPi`/`short_contract_excess`
to `s`, `u := x`, the set `insert v X` (so `(insert v X).erase v = X` by
`Finset.erase_insert`), then `short_transfer_inPi`/`short_transfer_excess` with
`short_pendant_transfer`. -/
theorem short_pendant_edge (r : ℕ) (s : ShortState V E) {X : Finset V} {v x : V} {e0 : E}
    (hvX : v ∉ X) (hx : x ∈ X) (he0 : e0 ∈ s.edges) (hends : s.ends e0 = s(x, v))
    (huniq : ∀ e ∈ s.edges, (∀ y ∈ s.ends e, y ∈ insert v X) → v ∈ s.ends e → e = e0) :
    (s.toM.InPi r (insert v X) ↔ s.toM.InPi r X) ∧
      s.toM.excess (insert v X) = s.toM.excess X := by
  have huv : x ≠ v := by
    rintro rfl
    exact hvX hx
  have hu : x ∈ insert v X := Finset.mem_insert_of_mem hx
  have hv : v ∈ insert v X := Finset.mem_insert_self v X
  obtain ⟨T1, T2⟩ := short_pendant_transfer s hvX hends huniq
  have hT := short_transfer_inPi r s (s.contract x v e0) T1 T2
  have hT2 := short_transfer_excess s (s.contract x v e0) T1 T2
  have hC := short_contract_inPi r s huv he0 hends hu hv
  have hE := short_contract_excess s huv he0 hends hu hv
  rw [Finset.erase_insert hvX] at hC hE
  exact ⟨hC.symm.trans hT, hE.symm.trans hT2⟩

-- proof of `short_pendant` by claude-haiku (fallback, compile round 1)
/-- Adding a vertex with at most one incident edge inside `insert v X`, not a loop, keeps
`Π_r` membership and excess.
Proof idea: if no live edge inside `insert v X` contains `v`, `short_pendant_isolated`.
Otherwise take one, `e0`; it is not a loop, so `s.ends e0 = s(x, v)` with `x ≠ v`
(`Sym2.ind`, `Sym2.mk_isDiag_iff`), `x ∈ insert v X` gives `x ∈ X`; `hdeg` gives
uniqueness; apply `short_pendant_edge`. -/
theorem short_pendant (r : ℕ) (s : ShortState V E) {X : Finset V} {v : V} (hvX : v ∉ X)
    (hdeg : ∀ e1 ∈ s.edges, ∀ e2 ∈ s.edges, (∀ y ∈ s.ends e1, y ∈ insert v X) →
      (∀ y ∈ s.ends e2, y ∈ insert v X) → v ∈ s.ends e1 → v ∈ s.ends e2 →
        e1 = e2 ∧ ¬ (s.ends e1).IsDiag) :
    (s.toM.InPi r (insert v X) ↔ s.toM.InPi r X) ∧
      s.toM.excess (insert v X) = s.toM.excess X := by
  have hex : ∀ z : Sym2 V, ∃ p q, z = s(p, q) := by
    intro z
    induction z using Sym2.ind with
    | _ p q => exact ⟨p, q, rfl⟩
  by_cases hE : ∃ e0 ∈ s.edges, v ∈ s.ends e0 ∧ ∀ y ∈ s.ends e0, y ∈ insert v X
  · obtain ⟨e0, he0, hv0, hin0⟩ := hE
    have hnd : ¬ (s.ends e0).IsDiag := (hdeg e0 he0 e0 he0 hin0 hin0 hv0 hv0).2
    obtain ⟨p, q, hz⟩ := hex (s.ends e0)
    have hpq : p ≠ q := by
      rintro rfl
      apply hnd
      rw [hz]
      exact Sym2.mk_isDiag_iff.mpr rfl
    have hv0' : v ∈ s(p, q) := by
      rw [← hz]
      exact hv0
    obtain ⟨x, hxe, hz'⟩ : ∃ x, x ≠ v ∧ s.ends e0 = s(x, v) := by
      rcases Sym2.mem_iff.mp hv0' with h | h
      · refine ⟨q, ?_, ?_⟩
        · intro hqv
          exact hpq (h.symm.trans hqv.symm)
        · rw [hz, h, Sym2.eq_swap]
      · refine ⟨p, ?_, ?_⟩
        · intro hpv
          exact hpq (hpv.trans h)
        · rw [hz, h]
    have hxX : x ∈ X :=
      (Finset.mem_insert.mp (hin0 x (by rw [hz']; exact Sym2.mem_mk_left x v))).resolve_left hxe
    have huniq : ∀ e ∈ s.edges, (∀ y ∈ s.ends e, y ∈ insert v X) → v ∈ s.ends e → e = e0 :=
      fun e he hin hve => (hdeg e he e0 he0 hin hin0 hve hv0).1
    exact short_pendant_edge r s hvX hxX he0 hz' huniq
  · have hiso : ∀ e ∈ s.edges, (∀ y ∈ s.ends e, y ∈ insert v X) → v ∉ s.ends e :=
      fun e he hin hve => hE ⟨e, he, hve, hin⟩
    exact short_pendant_isolated r s hvX hiso

/-! ### Degrees -/

-- proof of `short_card_le_deg` by claude-haiku (fallback, compile round 1)
/-- Each live edge at `v` contributes at least one to the degree.
Proof idea: unfold `deg`; `card (filter) = ∑_{e ∈ filter} 1 ≤ ∑_{e ∈ filter} term ≤
∑_{e ∈ s.edges} term` (`Finset.card_eq_sum_ones`, `Finset.sum_filter`,
`Finset.sum_le_sum`); the term is `≥ 1` when `v ∈ s.ends e` (`s(v,v)` case gives 2). -/
theorem short_card_le_deg (s : ShortState V E) (v : V) :
    (s.edges.filter (fun e => v ∈ s.ends e)).card ≤ s.deg v := by
  unfold ShortState.deg
  rw [Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum (fun e he => ?_)) (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hv : v ∈ s.ends e := (Finset.mem_filter.mp he).2
  split_ifs with h1 h2 <;> first | norm_num | exact absurd hv h2

-- proof of `short_deg_eq_card` by claude-haiku (fallback, compile round 1)
/-- Without a loop at `v`, the degree counts the live edges at `v`.
Proof idea: unfold `deg`; the `s(v, v)` branch never fires on live edges (`hl`), so the
summand is `if v ∈ s.ends e then 1 else 0`; `Finset.sum_boole` / `Finset.card_filter`. -/
theorem short_deg_eq_card (s : ShortState V E) (v : V) (hl : ¬ s.HasLoop v) :
    s.deg v = (s.edges.filter (fun e => v ∈ s.ends e)).card := by
  unfold ShortState.deg
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hne : s.ends e ≠ s(v, v) := fun h => hl ⟨e, he, h⟩
  simp [hne]

-- proof of `short_not_diag` by claude-haiku (fallback, compile round 1)
/-- An edge at a vertex without a loop is not a loop.
Proof idea: a diagonal `Sym2` containing `v` is `s(v, v)` (`Sym2.ind`,
`Sym2.mk_isDiag_iff`, `Sym2.mem_iff`), which would be a loop at `v`. -/
theorem short_not_diag (s : ShortState V E) {v : V} (hl : ¬ s.HasLoop v) {e : E}
    (he : e ∈ s.edges) (hv : v ∈ s.ends e) : ¬ (s.ends e).IsDiag := by
  intro hd
  have hex : ∀ z : Sym2 V, ∃ p q, z = s(p, q) := by
    intro z
    induction z using Sym2.ind with
    | _ p q => exact ⟨p, q, rfl⟩
  obtain ⟨p, q, hz⟩ := hex (s.ends e)
  rw [hz] at hd hv
  have hpq : p = q := Sym2.mk_isDiag_iff.mp hd
  have hvp : v = p := by
    rcases Sym2.mem_iff.mp hv with h | h
    · exact h
    · exact h.trans hpq.symm
  exact hl ⟨e, he, by rw [hz, hvp, hpq]⟩

-- proof of `short_deg_le_one` by claude-haiku (fallback, compile round 3)
/-- Degree at most one: at most one live edge at `v`, and it is not a loop.
Proof idea: a loop at `v` contributes 2 (`deg ≥ 2` via `Finset.single_le_sum`), so
`¬ s.HasLoop v`; then `short_deg_eq_card` gives a filter of card `≤ 1`
(`Finset.card_le_one`), and `short_not_diag`. -/
theorem short_deg_le_one (s : ShortState V E) (v : V) (h : s.deg v ≤ 1) :
    ∀ e1 ∈ s.edges, ∀ e2 ∈ s.edges, v ∈ s.ends e1 → v ∈ s.ends e2 →
      e1 = e2 ∧ ¬ (s.ends e1).IsDiag := by
  intro e1 he1 e2 he2 h1 h2
  have hl : ¬ s.HasLoop v := by
    rintro ⟨e, he, hse⟩
    have hif : (if s.ends e = s(v, v) then 2 else if v ∈ s.ends e then 1 else 0) = 2 := by
      simp [hse]
    have hle : (if s.ends e = s(v, v) then 2 else if v ∈ s.ends e then 1 else 0) ≤ s.deg v := by
      unfold ShortState.deg
      exact Finset.single_le_sum (f := fun x => (if s.ends x = s(v, v) then 2 else if v ∈ s.ends x then 1 else 0)) (fun _ _ => Nat.zero_le _) he
    rw [hif] at hle
    omega
  have hd := short_deg_eq_card s v hl
  have hcard : (s.edges.filter (fun e => v ∈ s.ends e)).card ≤ 1 := by omega
  have hm1 : e1 ∈ s.edges.filter (fun e => v ∈ s.ends e) := Finset.mem_filter.mpr ⟨he1, h1⟩
  have hm2 : e2 ∈ s.edges.filter (fun e => v ∈ s.ends e) := Finset.mem_filter.mpr ⟨he2, h2⟩
  exact ⟨Finset.card_le_one.mp hcard _ hm1 _ hm2, short_not_diag s hl he1 h1⟩

-- proof of `short_deg_two_other` by claude-haiku (fallback, compile round 1)
/-- Degree two, no loop, one known edge `e` at `w`: at most one other live edge at `w`.
Proof idea: `short_deg_eq_card`: the filter of live edges at `w` has card 2 and contains
`e`, `e1`, `e2`; if `e1 ≠ e2` (both `≠ e`) then `{e, e1, e2}` has card 3 inside it;
`Finset.card_le_card`. -/
theorem short_deg_two_other (s : ShortState V E) (w : V) (hl : ¬ s.HasLoop w)
    (hd : s.deg w = 2) {e : E} (he : e ∈ s.edges) (hwe : w ∈ s.ends e) :
    ∀ e1 ∈ s.edges, ∀ e2 ∈ s.edges, e1 ≠ e → e2 ≠ e → w ∈ s.ends e1 → w ∈ s.ends e2 →
      e1 = e2 := by
  intro e1 he1 e2 he2 hne1 hne2 h1 h2
  by_contra hne
  have hd' := short_deg_eq_card s w hl
  have hcard : (s.edges.filter (fun e => w ∈ s.ends e)).card = 2 := by omega
  have hlt : 2 < (s.edges.filter (fun e => w ∈ s.ends e)).card := by
    rw [Finset.two_lt_card]
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hwe⟩, e1, Finset.mem_filter.mpr ⟨he1, h1⟩,
      e2, Finset.mem_filter.mpr ⟨he2, h2⟩, fun h => hne1 h.symm, fun h => hne2 h.symm, hne⟩
  omega

-- proof of `short_deg_loop_unique` by claude-haiku (fallback, compile round 3)
/-- Degree two with a loop `e` at `x`: `e` is the only live edge at `x`.
Proof idea: unfold `deg`; split off the term of `e` (value 2, `Finset.add_sum_erase`); every
other live edge at `x` would add at least 1 (`Finset.single_le_sum` on `s.edges.erase e`);
`omega`. -/
theorem short_deg_loop_unique (s : ShortState V E) (x : V) (hd : s.deg x = 2) {e : E}
    (he : e ∈ s.edges) (hends : s.ends e = s(x, x)) :
    ∀ e' ∈ s.edges, x ∈ s.ends e' → e' = e := by
  intro e' he' hx
  by_contra hne
  have hsplit : (if s.ends e = s(x, x) then 2 else if x ∈ s.ends e then 1 else 0) +
      ∑ y ∈ s.edges.erase e, (if s.ends y = s(x, x) then 2 else if x ∈ s.ends y then 1 else 0)
        = 2 := by
    unfold ShortState.deg at hd
    rw [← Finset.add_sum_erase s.edges _ he] at hd
    exact hd
  have hmem2 : e' ∈ s.edges.erase e := Finset.mem_erase.mpr ⟨hne, he'⟩
  have h2 : (if s.ends e' = s(x, x) then 2 else if x ∈ s.ends e' then 1 else 0) ≤
      ∑ y ∈ s.edges.erase e, (if s.ends y = s(x, x) then 2 else if x ∈ s.ends y then 1 else 0) :=
    Finset.single_le_sum (f := fun y => (if s.ends y = s(x, x) then 2 else if x ∈ s.ends y then 1 else 0))
      (fun _ _ => Nat.zero_le _) hmem2
  have hte : (if s.ends e = s(x, x) then 2 else if x ∈ s.ends e then 1 else 0) = 2 := by
    simp [hends]
  have hte' : 1 ≤ (if s.ends e' = s(x, x) then 2 else if x ∈ s.ends e' then 1 else 0) := by
    by_cases h : s.ends e' = s(x, x)
    · simp [h]
    · simp [h, hx]
  omega

/-- Degree at most one: the hypothesis of `short_pendant` holds for every `X`. -/
theorem short_pendant_deg1 (r : ℕ) (s : ShortState V E) {X : Finset V} {v : V} (hvX : v ∉ X)
    (hd : s.deg v ≤ 1) :
    (s.toM.InPi r (insert v X) ↔ s.toM.InPi r X) ∧
      s.toM.excess (insert v X) = s.toM.excess X :=
  short_pendant r s hvX (fun e1 he1 e2 he2 _ _ h1 h2 => short_deg_le_one s v hd e1 he1 e2 he2 h1 h2)

-- proof of `short_pendant_deg2` by claude-haiku (fallback, compile round 1)
/-- A vertex `w` of degree two without loops, one of whose edges `e` leaves `insert w X`,
is pendant or isolated in `s[insert w X]`.
Proof idea: `short_pendant`; two live edges at `w` inside `insert w X` are both `≠ e`
(`hout`), so equal by `short_deg_two_other`; neither is a loop (`short_not_diag`). -/
theorem short_pendant_deg2 (r : ℕ) (s : ShortState V E) {X : Finset V} {w : V} {e : E}
    (hwX : w ∉ X) (hl : ¬ s.HasLoop w) (hd : s.deg w = 2) (he : e ∈ s.edges)
    (hwe : w ∈ s.ends e) (hout : ¬ ∀ y ∈ s.ends e, y ∈ insert w X) :
    (s.toM.InPi r (insert w X) ↔ s.toM.InPi r X) ∧
      s.toM.excess (insert w X) = s.toM.excess X := by
  refine short_pendant r s hwX (fun e1 he1 e2 he2 hi1 hi2 hw1 hw2 => ?_)
  have hne1 : e1 ≠ e := by
    rintro rfl
    exact hout hi1
  have hne2 : e2 ≠ e := by
    rintro rfl
    exact hout hi2
  exact ⟨short_deg_two_other s w hl hd he hwe e1 he1 e2 he2 hne1 hne2 hw1 hw2,
    short_not_diag s hl he1 hw1⟩

/-! ### Deleting vertices, contracting: basic facts -/

-- proof of `short_delVerts_wf` by claude-haiku (fallback, compile round 1)
/-- Deleting vertices keeps a state well formed.
Proof idea: unfold `WF`, `delVerts`; a kept edge has no end in `D`
(`Finset.mem_filter`) and its ends are live in `s`; `Finset.mem_sdiff`. -/
theorem short_delVerts_wf (s : ShortState V E) (D : Finset V) (hs : s.WF) :
    (s.delVerts D).WF := by
  intro e he x hx
  have he' : e ∈ s.edges ∧ ∀ y ∈ s.ends e, y ∉ D := Finset.mem_filter.mp he
  have hx' : x ∈ s.ends e := hx
  exact Finset.mem_sdiff.mpr ⟨hs e he'.1 x hx', he'.2 x hx'⟩

-- proof of `short_delVerts_sub_t` by claude-haiku (fallback, compile round 1)
/-- Live edges of `s.delVerts D` are live edges of `s` with the same ends
(`Sub (s.delVerts D) s Y`). Proof idea: unfold `delVerts`; `Finset.mem_filter`. -/
theorem short_delVerts_sub_t (s : ShortState V E) (D Y : Finset V) :
    ∀ e ∈ (s.delVerts D).edges, (∀ x ∈ (s.delVerts D).ends e, x ∈ Y) →
      e ∈ s.edges ∧ s.ends e = (s.delVerts D).ends e := by
  intro e he _
  exact ⟨(Finset.mem_filter.mp he).1, rfl⟩

-- proof of `short_delVerts_sub_s` by claude-haiku (fallback, compile round 1)
/-- Away from `D`, live edges of `s` are live edges of `s.delVerts D`
(`Sub s (s.delVerts D) Y` when `Y ∩ D = ∅`). Proof idea: unfold `delVerts`;
`Finset.mem_filter`; an end in `Y` is not in `D`. -/
theorem short_delVerts_sub_s (s : ShortState V E) (D Y : Finset V) (hY : ∀ y ∈ Y, y ∉ D) :
    ∀ e ∈ s.edges, (∀ x ∈ s.ends e, x ∈ Y) →
      e ∈ (s.delVerts D).edges ∧ (s.delVerts D).ends e = s.ends e := by
  intro e he hYe
  exact ⟨Finset.mem_filter.mpr ⟨he, fun x hx => hY x (hYe x hx)⟩, rfl⟩

-- proof of `short_contract_wf` by claude-haiku (fallback, compile round 2)
/-- Contraction keeps a state well formed (given `u` live and `u ≠ v`).
Proof idea: unfold `WF`, `contract`; an end of a kept edge is `f y` for an end `y` of a
live edge (`Sym2.mem_map`): if `y = v` it is `u ∈ s.verts.erase v`, else it is
`y ∈ s.verts`, `y ≠ v`. -/
theorem short_contract_wf (s : ShortState V E) (u v : V) (e : E) (hs : s.WF)
    (hu : u ∈ s.verts) (huv : u ≠ v) : (s.contract u v e).WF := by
  intro f hf x hx
  have hf' := Finset.mem_erase.mp hf
  have hx' : x ∈ Sym2.map (fun y => if y = v then u else y) (s.ends f) := hx
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx'
  have hyv : y ∈ s.verts := hs f hf'.2 y hy
  show (if y = v then u else y) ∈ s.verts.erase v
  by_cases h : y = v
  · rw [if_pos h]
    exact Finset.mem_erase.mpr ⟨huv, hu⟩
  · rw [if_neg h]
    exact Finset.mem_erase.mpr ⟨h, hyv⟩

/-- An outside component lies outside `B`. Proof idea: unfold `outComp`;
`short_compVerts_subset`. -/
theorem short_outComp_subset (s : ShortState V E) (B : Finset V) (v : V) :
    s.outComp B v ⊆ s.verts \ B :=
  short_compVerts_subset _ _ _

/-- A vertex lies in its own outside component. -/
theorem short_mem_outComp_self (s : ShortState V E) (B : Finset V) {v : V}
    (hv : v ∈ s.verts \ B) : v ∈ s.outComp B v :=
  short_mem_compVerts_self _ hv

/-! ### The initial state -/

section OfSet

variable {E' : Type*} [Fintype E'] [DecidableEq E']

-- proof of `short_ofSet_adj` by claude-haiku (fallback, compile round 2)
/-- `ofSet G U` has the adjacency of `G` on `X ⊆ U`.
Proof idea: `SimpleGraph.ext`; `short_adj_iff`; a `G`-edge with ends `s(a, b)`, `a, b ∈ X`,
lies in `G.edgesIn U` (`inPi_zero_mono_mem_edgesIn`, `Sym2.mem_iff`); unfold `ofSet`,
`MGraph.adjGraph`. -/
theorem short_ofSet_adj (G : MGraph V E') (U : Finset V) {X : Finset V} (hX : X ⊆ U) :
    (ofSet G U).toM.adjGraph X = G.adjGraph X := by
  ext a b
  rw [short_adj_iff]
  constructor
  · rintro ⟨ha, hb, hab, e, _, hse⟩
    exact ⟨ha, hb, hab, e, hse⟩
  · rintro ⟨ha, hb, hab, e, hse⟩
    refine ⟨ha, hb, hab, e, ?_, hse⟩
    show e ∈ G.edgesIn U
    rw [MGraph.inPi_zero_mono_mem_edgesIn]
    intro u hu
    rw [hse] at hu
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact hX ha
    · exact hX hb

-- proof of `short_ofSet_card_filter` by claude-haiku (fallback, compile round 2)
open Classical in
/-- Counting live edges of `ofSet G U` with a property of their ends that forces them into
`G.edgesIn U` is counting edges of `G`.
Proof idea: `short_card_subtype_filter` (with `P e := Q (G.ends e)`); then the filter of
`G.edgesIn U` equals the filter of `univ` by `hQ` (`Finset.filter_congr`/`ext`). -/
theorem short_ofSet_card_filter (G : MGraph V E') (U : Finset V) (Q : Sym2 V → Prop)
    (hQ : ∀ e, Q (G.ends e) → e ∈ G.edgesIn U) :
    ((ofSet G U).edges.filter (fun e => Q ((ofSet G U).ends e))).card =
      (univ.filter (fun e => Q (G.ends e))).card := by
  have h1 : (G.edgesIn U).filter (fun e => Q (G.ends e)) = univ.filter (fun e => Q (G.ends e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hQ e h, h⟩⟩
  exact congrArg Finset.card h1

-- proof of `short_ofSet_edgesIn_card` by claude-haiku (fallback, compile round 3)
/-- `|E(ofSet G U [X])| = |E(G[X])|` for `X ⊆ U`.
Proof idea: `short_card_edgesIn`, then `short_ofSet_card_filter` with
`Q z := ∀ x ∈ z, x ∈ X` (an edge inside `X ⊆ U` is in `G.edgesIn U`); unfold
`MGraph.edgesIn`. -/
theorem short_ofSet_edgesIn_card (G : MGraph V E') (U : Finset V) {X : Finset V}
    (hX : X ⊆ U) : ((ofSet G U).toM.edgesIn X).card = (G.edgesIn X).card := by
  rw [short_card_edgesIn]
  have hQ : ∀ e, (fun z => ∀ x ∈ z, x ∈ X) (G.ends e) → e ∈ G.edgesIn U := by
    intro e he
    exact (MGraph.inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => hX (he u hu))
  have key := short_ofSet_card_filter G U (fun z => ∀ x ∈ z, x ∈ X) hQ
  convert key using 2
  all_goals (ext e; simp [MGraph.edgesIn])

-- proof of `short_ofSet_compEdges_card` by claude-haiku (fallback, compile round 2)
/-- Component edge counts of `ofSet G U` and `G` agree on `X ⊆ U`.
Proof idea: `short_compEdges_eq` on both sides; the component vertex sets agree
(unfold `MGraph.compVerts`, `short_ofSet_adj`); then `short_ofSet_edgesIn_card` with the
component (a subset of `X ⊆ U`). -/
theorem short_ofSet_compEdges_card (G : MGraph V E') (U : Finset V) {X : Finset V}
    (hX : X ⊆ U) (v : V) :
    ((ofSet G U).toM.compEdges X v).card = (G.compEdges X v).card := by
  have hC : (ofSet G U).toM.compVerts X v = G.compVerts X v := by
    unfold MGraph.compVerts
    rw [short_ofSet_adj G U hX]
  rw [short_compEdges_eq, short_compEdges_eq, hC]
  exact short_ofSet_edgesIn_card G U ((short_compVerts_subset G X v).trans hX)

end OfSet

end ShortState

end SubexpDeletion
