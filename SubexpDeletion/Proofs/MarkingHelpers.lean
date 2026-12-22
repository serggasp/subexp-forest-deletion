module

public import SubexpDeletion.Marking
public import SubexpDeletion.Forest
public import SubexpDeletion.Proofs.ExcessNonneg

@[expose] public section

/-!
# Helpers for `lem:marking`: general graph and finset facts

General facts about the vertex-set model of `SubexpDeletion.Basic`:
components (`compVerts`), connectivity inside a set, `edgesIn`,
`edgesBetween`, forests (`InPi 0`), `att`, and the edge-restricted graph
`markSub G S a` (edges outside `S` are turned into loops at a vertex `a`
that lies outside every set we look at).

Useful proved lemmas from the imports:
* `inPi_zero_mono_mem_edgesIn : e ∈ G.edgesIn X ↔ ∀ u ∈ G.ends e, u ∈ X`;
* `inPi_zero_mono_mem_compVerts : w ∈ G.compVerts X v ↔ w ∈ X ∧ (G.adjGraph X).Reachable v w`;
* `inPi_zero_mono_mem_compEdges`;
* `inPi_zero_mono_cross H W w u : w ∈ W → u ∉ W → H.Reachable w u → ∃ x y, x ∈ W ∧ y ∉ W ∧ H.Adj x y`;
* `inPi_zero_mono : G.InPi 0 X → Y ⊆ X → G.InPi 0 Y`;
* `inPi_zero_insert_pendant`, `inPi_zero_empty`, `not_mem_of_loop`;
* `excess_nonneg : 0 ≤ G.excess X`.

`Sym2` facts: `Sym2.eq_iff : s(a, b) = s(c, d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c)`,
`Sym2.eq_swap`, `Sym2.mem_iff`, `Sym2.mem_mk_left`, `Sym2.mem_mk_right`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Membership and basic component facts -/

/-- Membership in `edgesBetween`. -/
theorem markMemEdgesBetween {X Y : Finset V} {e : E} :
    e ∈ G.edgesBetween X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(x, y) := by
  classical
  unfold edgesBetween
  simp

/-- Adjacency in `adjGraph` unfolds by definition. -/
theorem markAdjIff {X : Finset V} {u w : V} :
    (G.adjGraph X).Adj u w ↔ u ∈ X ∧ w ∈ X ∧ u ≠ w ∧ ∃ e, G.ends e = s(u, w) := Iff.rfl

/-- A component lies in its vertex set. -/
theorem markCompSub (X : Finset V) (v : V) : G.compVerts X v ⊆ X := fun _ hw =>
  ((inPi_zero_mono_mem_compVerts G).mp hw).1

/-- A vertex of `X` lies in its own component. -/
theorem markSelfMem {X : Finset V} {v : V} (hv : v ∈ X) : v ∈ G.compVerts X v :=
  (inPi_zero_mono_mem_compVerts G).mpr ⟨hv, SimpleGraph.Reachable.refl v⟩

/-- `adjGraph` is monotone in the vertex set. -/
theorem markAdjMono {X Y : Finset V} (h : X ⊆ Y) : G.adjGraph X ≤ G.adjGraph Y :=
  fun _ _ ⟨hu, hv, huv, he⟩ => ⟨h hu, h hv, huv, he⟩

/-- Reachability is monotone in the vertex set. -/
theorem markReachMono {X Y : Finset V} (h : X ⊆ Y) {u w : V}
    (hr : (G.adjGraph X).Reachable u w) : (G.adjGraph Y).Reachable u w :=
  hr.mono (G.markAdjMono h)

-- proof of `markCompMono` by claude-haiku (fallback, compile round 1)
/-- Components are monotone in the vertex set.
Proof: unfold with `inPi_zero_mono_mem_compVerts`; use `h` and `markReachMono`. -/
theorem markCompMono {X Y : Finset V} (h : X ⊆ Y) (v : V) :
    G.compVerts X v ⊆ G.compVerts Y v := by
  intro w hw
  obtain ⟨hwX, hr⟩ := (inPi_zero_mono_mem_compVerts G).mp hw
  exact (inPi_zero_mono_mem_compVerts G).mpr ⟨h hwX, G.markReachMono h hr⟩

-- proof of `markCompNotMem` by claude-haiku (fallback, compile round 1)
/-- The component of a vertex outside `X` is empty.
Proof: if `w ∈ G.compVerts X v` then `w ∈ X` and `(G.adjGraph X).Reachable v w`.
Take a walk `p` from `v` to `w`; if it is `nil` then `w = v ∉ X`, a contradiction;
otherwise its first step is an `Adj v _`, which requires `v ∈ X`
(`markAdjIff`). (Or: `cases p` on `Reachable` via `obtain ⟨p⟩`.) -/
theorem markCompNotMem {X : Finset V} {v : V} (hv : v ∉ X) : G.compVerts X v = ∅ := by
  ext w
  constructor
  · intro hw
    obtain ⟨hwX, hr⟩ := (inPi_zero_mono_mem_compVerts G).mp hw
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact absurd hwX hv
    | cons h _ => exact absurd ((G.markAdjIff).mp h).1 hv
  · intro hw
    simp at hw

-- proof of `markCompEqOfMem` by claude-haiku (fallback, compile round 1)
/-- Same component. Proof: `ext u`; by `inPi_zero_mono_mem_compVerts`,
`hw` gives `Reachable v w`; then `Reachable w u ↔ Reachable v u` using
`Reachable.trans` and `Reachable.symm`. -/
theorem markCompEqOfMem {X : Finset V} {v w : V} (hw : w ∈ G.compVerts X v) :
    G.compVerts X w = G.compVerts X v := by
  obtain ⟨_, hw_reach⟩ := (inPi_zero_mono_mem_compVerts G).mp hw
  ext u
  constructor
  · intro hu
    obtain ⟨h1, h2⟩ := (inPi_zero_mono_mem_compVerts G).mp hu
    exact (inPi_zero_mono_mem_compVerts G).mpr ⟨h1, hw_reach.trans h2⟩
  · intro hu
    obtain ⟨h1, h2⟩ := (inPi_zero_mono_mem_compVerts G).mp hu
    exact (inPi_zero_mono_mem_compVerts G).mpr ⟨h1, hw_reach.symm.trans h2⟩

-- proof of `markMemCompSymm` by claude-haiku (fallback, compile round 1)
/-- Symmetry of "lies in the component of". Proof: membership lemma and
`Reachable.symm`. -/
theorem markMemCompSymm {X : Finset V} {v w : V} (hw : w ∈ G.compVerts X v) (hv : v ∈ X) :
    v ∈ G.compVerts X w := by
  obtain ⟨_, hr⟩ := (inPi_zero_mono_mem_compVerts G).mp hw
  exact (inPi_zero_mono_mem_compVerts G).mpr ⟨hv, hr.symm⟩

-- proof of `markCompClosed` by claude-haiku (fallback, compile round 1)
/-- A component is closed under adjacency in `G[X]`. Proof: `y ∈ X` from
`hxy` (`markAdjIff`); `Reachable v x` from `hx`, then
`Reachable v y := hvx.trans hxy.reachable`. -/
theorem markCompClosed {X : Finset V} {v x y : V} (hx : x ∈ G.compVerts X v)
    (hxy : (G.adjGraph X).Adj x y) : y ∈ G.compVerts X v := by
  obtain ⟨_, hvx⟩ := (inPi_zero_mono_mem_compVerts G).mp hx
  have hy : y ∈ X := ((G.markAdjIff).mp hxy).2.1
  exact (inPi_zero_mono_mem_compVerts G).mpr ⟨hy, hvx.trans hxy.reachable⟩

theorem markReachInComp_aux {X : Finset V} {v a b : V} (p : (G.adjGraph X).Walk a b) :
    a ∈ G.compVerts X v → (G.adjGraph (G.compVerts X v)).Reachable a b := by
  induction p with
  | nil => intro _; exact SimpleGraph.Reachable.refl _
  | @cons a x b hadj p' ih =>
    intro ha
    have hx : x ∈ G.compVerts X v := G.markCompClosed ha hadj
    have hadj' : (G.adjGraph (G.compVerts X v)).Adj a x := by
      obtain ⟨_, _, h3, h4⟩ := (G.markAdjIff).mp hadj
      exact (G.markAdjIff).mpr ⟨ha, hx, h3, h4⟩
    exact (SimpleGraph.Adj.reachable hadj').trans (ih hx)

-- proof of `markReachInComp` by claude-haiku (fallback, compile round 2)
/-- A reachability in `G[X]` from `v` is a reachability inside the component of `v`.
Proof: `obtain ⟨p⟩ := h`; `induction p` (generalising nothing: the start
vertex of a `cons` is the current `v`):
* `nil`: `Reachable.refl`;
* `cons hadj p ih` with `hadj : Adj v x`, `ih : (G.adjGraph (G.compVerts X x)).Reachable x u`:
  `x ∈ G.compVerts X v` (since `v ∈ X` by `hadj` and `Reachable v x`), so
  `G.compVerts X x = G.compVerts X v` by `markCompEqOfMem`; rewrite `ih`;
  the edge `v ~ x` is an adjacency of `G.adjGraph (G.compVerts X v)`
  (both ends in it, use `markSelfMem`); conclude with `Reachable.trans`. -/
theorem markReachInComp {X : Finset V} {v u : V} (h : (G.adjGraph X).Reachable v u) :
    (G.adjGraph (G.compVerts X v)).Reachable v u := by
  obtain ⟨p⟩ := h
  by_cases hv : v ∈ X
  · exact G.markReachInComp_aux p (G.markSelfMem hv)
  · cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ => exact absurd ((G.markAdjIff).mp hadj).1 hv

-- proof of `markCompConn` by claude-haiku (fallback, compile round 1)
/-- A component is connected inside itself. Proof: from `hu`, `hu'` get
`Reachable v u`, `Reachable v u'` in `G[X]`; apply `markReachInComp` to both
and combine with `symm`/`trans`. -/
theorem markCompConn {X : Finset V} {v : V} :
    ∀ u ∈ G.compVerts X v, ∀ u' ∈ G.compVerts X v,
      (G.adjGraph (G.compVerts X v)).Reachable u u' := by
  intro u hu u' hu'
  have h1 := (inPi_zero_mono_mem_compVerts G).mp hu
  have h2 := (inPi_zero_mono_mem_compVerts G).mp hu'
  exact (G.markReachInComp h1.2).symm.trans (G.markReachInComp h2.2)

theorem markCompSubClosed_walk {X C : Finset V}
    (hC : ∀ x ∈ C, ∀ y, (G.adjGraph X).Adj x y → y ∈ C) {a b : V}
    (p : (G.adjGraph X).Walk a b) : a ∈ C → b ∈ C := by
  induction p with
  | nil => exact id
  | @cons a x b hadj p' ih => exact fun ha => ih (hC _ ha _ hadj)

-- proof of `markCompSubClosed` by claude-haiku (fallback, compile round 2)
/-- A set closed under adjacency of `G[X]` and containing `v` contains the
component of `v`. Proof: let `w ∈ G.compVerts X v`, so `Reachable v w`;
apply `inPi_zero_insert_pendant_closed G (fun x => x ∈ C)` (or induct on a
walk) using `hC`. -/
theorem markCompSubClosed {X C : Finset V} {v : V} (hv : v ∈ C)
    (hC : ∀ x ∈ C, ∀ y, (G.adjGraph X).Adj x y → y ∈ C) : G.compVerts X v ⊆ C := by
  intro w hw
  obtain ⟨_, hr⟩ := (inPi_zero_mono_mem_compVerts G).mp hw
  obtain ⟨p⟩ := hr
  exact G.markCompSubClosed_walk hC p hv

-- proof of `markCompEq` by claude-haiku (fallback, compile round 1)
/-- Characterisation of a component: a subset `K ⊆ X` containing `v`,
connected inside itself and closed under adjacency of `G[X]`, is the
component of `v`. Proof: `⊆` by `markCompSubClosed`; `⊇`: for `u ∈ K`,
`(G.adjGraph K).Reachable v u` by `hK`, lift with `markReachMono hKX`. -/
theorem markCompEq {X K : Finset V} {v : V} (hKX : K ⊆ X) (hv : v ∈ K)
    (hK : ∀ u ∈ K, ∀ u' ∈ K, (G.adjGraph K).Reachable u u')
    (hcl : ∀ x ∈ K, ∀ y, (G.adjGraph X).Adj x y → y ∈ K) : G.compVerts X v = K := by
  ext u
  constructor
  · intro hu
    exact G.markCompSubClosed hv hcl hu
  · intro hu
    have hR := hK v hv u hu
    exact (inPi_zero_mono_mem_compVerts G).mpr ⟨hKX hu, G.markReachMono hKX hR⟩

-- proof of `markConnSelfComp` by claude-haiku (fallback, compile round 1)
/-- A connected set is its own component. Proof: `markCompEq` with `X = K`;
closure is the `w ∈ X` part of `markAdjIff`. -/
theorem markConnSelfComp {K : Finset V} {v : V} (hv : v ∈ K)
    (hK : ∀ u ∈ K, ∀ u' ∈ K, (G.adjGraph K).Reachable u u') : G.compVerts K v = K := by
  exact G.markCompEq (subset_refl _) hv hK (fun _ _ _ hxy => ((G.markAdjIff).mp hxy).2.1)

-- proof of `markCompEdgesEq` by claude-haiku (fallback, compile round 1)
/-- `compEdges` is `edgesIn` of the component. Proof: `ext e`; use
`inPi_zero_mono_mem_compEdges`, `inPi_zero_mono_mem_edgesIn` and
`markCompSub` (ends in the component are in `X`). -/
theorem markCompEdgesEq (X : Finset V) (v : V) :
    G.compEdges X v = G.edgesIn (G.compVerts X v) := by
  ext e
  constructor
  · intro h
    obtain ⟨_, h2⟩ := (inPi_zero_mono_mem_compEdges G).mp h
    exact (inPi_zero_mono_mem_edgesIn G).mpr h2
  · intro h
    have h1 := (inPi_zero_mono_mem_edgesIn G).mp h
    refine (inPi_zero_mono_mem_compEdges G).mpr ⟨?_, h1⟩
    exact (inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => G.markCompSub X v (h1 u hu))

-- proof of `markNumCompOne` by claude-haiku (fallback, compile round 1)
/-- A non-empty connected set has one component. Proof: unfold `numComp`;
the image `K.image (G.adjGraph K).connectedComponentMk` is `{mk v}` for
`v ∈ K`, because `ConnectedComponent.eq` turns `hK` into equal images; use
`Finset.card_eq_one` / `Finset.image_const`-style reasoning. -/
theorem markNumCompOne {K : Finset V} (hne : K.Nonempty)
    (hK : ∀ u ∈ K, ∀ u' ∈ K, (G.adjGraph K).Reachable u u') : G.numComp K = 1 := by
  obtain ⟨v, hv⟩ := hne
  unfold numComp
  rw [Finset.card_eq_one]
  refine ⟨(G.adjGraph K).connectedComponentMk v, ?_⟩
  ext c
  simp only [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr (hK u hu v hv)
  · rintro rfl
    exact ⟨v, hv, rfl⟩

-- proof of `markCardLeEdges` by claude-haiku (fallback, compile round 1)
/-- A connected set has at least `|K| - 1` edges. Proof: `excess_nonneg G K`
unfolds (`excess`) to `0 ≤ |E| - |K| + numComp K` in `ℤ`; rewrite
`markNumCompOne`; `omega`. -/
theorem markCardLeEdges {K : Finset V} (hne : K.Nonempty)
    (hK : ∀ u ∈ K, ∀ u' ∈ K, (G.adjGraph K).Reachable u u') :
    K.card ≤ (G.edgesIn K).card + 1 := by
  have h := G.excess_nonneg K
  unfold excess at h
  rw [G.markNumCompOne hne hK] at h
  omega

-- proof of `markConnUnion` by claude-haiku (fallback, compile round 1)
/-- Two connected sets joined by an edge form a connected set. Proof: lift
reachabilities inside `K₁`, `K₂` to `K₁ ∪ K₂` (`markReachMono`); for
`u ∈ K₁`, `u' ∈ K₂` go `u → x₁ → x₂ → u'` with `hadj.reachable`; the other
cases are symmetric. -/
theorem markConnUnion {K₁ K₂ : Finset V} {x₁ x₂ : V}
    (h₁ : ∀ u ∈ K₁, ∀ u' ∈ K₁, (G.adjGraph K₁).Reachable u u')
    (h₂ : ∀ u ∈ K₂, ∀ u' ∈ K₂, (G.adjGraph K₂).Reachable u u')
    (hx₁ : x₁ ∈ K₁) (hx₂ : x₂ ∈ K₂) (hadj : (G.adjGraph (K₁ ∪ K₂)).Adj x₁ x₂) :
    ∀ u ∈ K₁ ∪ K₂, ∀ u' ∈ K₁ ∪ K₂, (G.adjGraph (K₁ ∪ K₂)).Reachable u u' := by
  have hx1 : ∀ w ∈ K₁ ∪ K₂, (G.adjGraph (K₁ ∪ K₂)).Reachable x₁ w := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact G.markReachMono Finset.subset_union_left (h₁ x₁ hx₁ w h)
    · exact hadj.reachable.trans (G.markReachMono Finset.subset_union_right (h₂ x₂ hx₂ w h))
  intro u hu u' hu'
  exact (hx1 u hu).symm.trans (hx1 u' hu')

-- proof of `markConnInsert` by claude-haiku (fallback, compile round 2)
/-- Adding a vertex joined by an edge to a connected set keeps it connected.
Proof: `insert ρ K = {ρ} ∪ K` (`Finset.insert_eq`); apply `markConnUnion`
with `K₁ = {ρ}` (connected: both points equal `ρ`), `x₁ = ρ`, `x₂ = y`; the
adjacency is `⟨_, _, hρy, e, he⟩`. -/
theorem markConnInsert {K : Finset V} {ρ y : V} {e : E}
    (hK : ∀ u ∈ K, ∀ u' ∈ K, (G.adjGraph K).Reachable u u') (hy : y ∈ K) (hρy : ρ ≠ y)
    (he : G.ends e = s(ρ, y)) :
    ∀ u ∈ insert ρ K, ∀ u' ∈ insert ρ K, (G.adjGraph (insert ρ K)).Reachable u u' := by
  have h1 : ∀ u ∈ ({ρ} : Finset V), ∀ u' ∈ ({ρ} : Finset V),
      (G.adjGraph ({ρ} : Finset V)).Reachable u u' := by
    intro u hu u' hu'
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hu']
  have hadj : (G.adjGraph ({ρ} ∪ K)).Adj ρ y :=
    (G.markAdjIff).mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self ρ),
      Finset.mem_union_right _ hy, hρy, e, he⟩
  rw [Finset.insert_eq]
  exact G.markConnUnion h1 hK (Finset.mem_singleton_self ρ) hy hadj

/-! ## `edgesIn` and `edgesBetween` -/

-- proof of `markEdgesInMono` by claude-haiku (fallback, compile round 1)
/-- `edgesIn` is monotone. Proof: `inPi_zero_mono_mem_edgesIn`. -/
theorem markEdgesInMono {X Y : Finset V} (h : X ⊆ Y) : G.edgesIn X ⊆ G.edgesIn Y := by
  intro e he
  exact (inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => h ((inPi_zero_mono_mem_edgesIn G).mp he u hu))

-- proof of `markEdgesBetweenMono` by claude-haiku (fallback, compile round 1)
/-- `edgesBetween` is monotone in both arguments. Proof: `markMemEdgesBetween`. -/
theorem markEdgesBetweenMono {K K' Z Z' : Finset V} (hK : K ⊆ K') (hZ : Z ⊆ Z') :
    G.edgesBetween K Z ⊆ G.edgesBetween K' Z' := by
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
  exact (G.markMemEdgesBetween).mpr ⟨x, hK hx, y, hZ hy, hxy⟩

-- proof of `markEdgesBetweenComm` by claude-haiku (fallback, compile round 1)
/-- `edgesBetween` is symmetric. Proof: `ext`; `markMemEdgesBetween`;
`Sym2.eq_swap`. -/
theorem markEdgesBetweenComm (K Z : Finset V) : G.edgesBetween K Z = G.edgesBetween Z K := by
  ext e
  constructor
  · intro he
    obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
    exact (G.markMemEdgesBetween).mpr ⟨y, hy, x, hx, by rw [hxy, Sym2.eq_swap]⟩
  · intro he
    obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
    exact (G.markMemEdgesBetween).mpr ⟨y, hy, x, hx, by rw [hxy, Sym2.eq_swap]⟩

-- proof of `markEdgesBetweenEmptyRight` by claude-haiku (fallback, compile round 1)
/-- No edges to the empty set. Proof: `markMemEdgesBetween`, `simp`. -/
theorem markEdgesBetweenEmptyRight (K : Finset V) : G.edgesBetween K ∅ = ∅ := by
  ext e
  constructor
  · intro he
    obtain ⟨_, _, y, hy, _⟩ := (G.markMemEdgesBetween).mp he
    simp at hy
  · intro he
    simp at he

-- proof of `markEdgesBetweenEmptyLeft` by claude-haiku (fallback, compile round 1)
/-- No edges from the empty set. Proof: `markMemEdgesBetween`, `simp`. -/
theorem markEdgesBetweenEmptyLeft (Z : Finset V) : G.edgesBetween ∅ Z = ∅ := by
  ext e
  constructor
  · intro he
    obtain ⟨x, hx, _, _, _⟩ := (G.markMemEdgesBetween).mp he
    simp at hx
  · intro he
    simp at he

-- proof of `markEdgesBetweenUnionRight` by claude-haiku (fallback, compile round 2)
/-- Union bound in the second argument. Proof: `edgesBetween K (Z₁ ∪ Z₂) ⊆
edgesBetween K Z₁ ∪ edgesBetween K Z₂` (membership), then `card_le_card`
and `card_union_le`. -/
theorem markEdgesBetweenUnionRight (K Z₁ Z₂ : Finset V) :
    (G.edgesBetween K (Z₁ ∪ Z₂)).card ≤
      (G.edgesBetween K Z₁).card + (G.edgesBetween K Z₂).card := by
  classical
  have hsub : G.edgesBetween K (Z₁ ∪ Z₂) ⊆ G.edgesBetween K Z₁ ∪ G.edgesBetween K Z₂ := by
    intro e he
    obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
    rcases Finset.mem_union.mp hy with h | h
    · exact Finset.mem_union_left _ ((G.markMemEdgesBetween).mpr ⟨x, hx, y, h, hxy⟩)
    · exact Finset.mem_union_right _ ((G.markMemEdgesBetween).mpr ⟨x, hx, y, h, hxy⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

-- proof of `markEdgesBetweenUnionLeft` by claude-haiku (fallback, compile round 2)
/-- Union bound in the first argument. Proof: as `markEdgesBetweenUnionRight`. -/
theorem markEdgesBetweenUnionLeft (K₁ K₂ Z : Finset V) :
    (G.edgesBetween (K₁ ∪ K₂) Z).card ≤
      (G.edgesBetween K₁ Z).card + (G.edgesBetween K₂ Z).card := by
  classical
  have hsub : G.edgesBetween (K₁ ∪ K₂) Z ⊆ G.edgesBetween K₁ Z ∪ G.edgesBetween K₂ Z := by
    intro e he
    obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ ((G.markMemEdgesBetween).mpr ⟨x, h, y, hy, hxy⟩)
    · exact Finset.mem_union_right _ ((G.markMemEdgesBetween).mpr ⟨x, h, y, hy, hxy⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

-- proof of `markEdgesBetweenUnionLeftEq` by claude-haiku (fallback, compile round 2)
/-- Additivity in the first argument for disjoint sets avoiding `Z`.
Proof: `edgesBetween (K₁ ∪ K₂) Z = edgesBetween K₁ Z ∪ edgesBetween K₂ Z`
(membership), and the two are disjoint: an edge in both has
`s(x₁, y₁) = s(x₂, y₂)` with `xᵢ ∈ Kᵢ`, `yᵢ ∈ Z`; by `Sym2.eq_iff` either
`x₁ = x₂` (contradicts `h₁₂`) or `x₁ = y₂ ∈ Z` (contradicts `hZ`). Then
`card_union_of_disjoint`. -/
theorem markEdgesBetweenUnionLeftEq {K₁ K₂ Z : Finset V} (h₁₂ : Disjoint K₁ K₂)
    (hZ : Disjoint (K₁ ∪ K₂) Z) :
    (G.edgesBetween (K₁ ∪ K₂) Z).card =
      (G.edgesBetween K₁ Z).card + (G.edgesBetween K₂ Z).card := by
  classical
  have hset : G.edgesBetween (K₁ ∪ K₂) Z = G.edgesBetween K₁ Z ∪ G.edgesBetween K₂ Z := by
    ext e
    constructor
    · intro he
      obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ ((G.markMemEdgesBetween).mpr ⟨x, h, y, hy, hxy⟩)
      · exact Finset.mem_union_right _ ((G.markMemEdgesBetween).mpr ⟨x, h, y, hy, hxy⟩)
    · intro he
      rcases Finset.mem_union.mp he with h | h
      · obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp h
        exact (G.markMemEdgesBetween).mpr ⟨x, Finset.mem_union_left _ hx, y, hy, hxy⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp h
        exact (G.markMemEdgesBetween).mpr ⟨x, Finset.mem_union_right _ hx, y, hy, hxy⟩
  have hdisj : Disjoint (G.edgesBetween K₁ Z) (G.edgesBetween K₂ Z) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨x1, hx1, y1, hy1, hxy1⟩ := (G.markMemEdgesBetween).mp h1
    obtain ⟨x2, hx2, y2, hy2, hxy2⟩ := (G.markMemEdgesBetween).mp h2
    have heq : s(x1, y1) = s(x2, y2) := hxy1.symm.trans hxy2
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact Finset.disjoint_left.mp h₁₂ hx1 (by rw [ha]; exact hx2)
    · exact Finset.disjoint_left.mp hZ (Finset.mem_union_left _ hx1) (by rw [ha]; exact hy2)
  rw [hset]
  exact Finset.card_union_of_disjoint hdisj

-- proof of `markEdgesInSplit` by claude-haiku (fallback, compile round 1)
/-- Splitting `edgesIn P` along a part `K` with no adjacency to the rest.
Proof: show `G.edgesIn P = G.edgesIn K ∪ G.edgesIn (P \ K)` and that these
are disjoint (an edge has an end, `Sym2` is never empty: use
`(G.ends e).ind`/`Sym2.mem_mk_left`). For `⊆`: an edge with ends `s(x, y)` in
`P` with `x ∈ K`, `y ∉ K` has `x ≠ y`, hence `(G.adjGraph P).Adj x y`,
contradicting `hno`; similarly with roles swapped (use `Adj.symm`). Then
`card_union_of_disjoint`. -/
theorem markEdgesInSplit {P K : Finset V} (hKP : K ⊆ P)
    (hno : ∀ x ∈ K, ∀ y ∈ P \ K, ¬ (G.adjGraph P).Adj x y) :
    (G.edgesIn P).card = (G.edgesIn K).card + (G.edgesIn (P \ K)).card := by
  classical
  have hset : G.edgesIn P = G.edgesIn K ∪ G.edgesIn (P \ K) := by
    ext e
    constructor
    · intro he
      have hE := (inPi_zero_mono_mem_edgesIn G).mp he
      by_cases hx : ∃ u ∈ G.ends e, u ∈ K
      · obtain ⟨x, hxe, hxK⟩ := hx
        refine Finset.mem_union_left _ ((inPi_zero_mono_mem_edgesIn G).mpr (fun w hw => ?_))
        by_contra hwK
        have hne : x ≠ w := by
          intro hxw
          apply hwK
          rw [← hxw]
          exact hxK
        have hmem := (Sym2.mem_and_mem_iff hne).mp ⟨hxe, hw⟩
        have hadj : (G.adjGraph P).Adj x w := (G.markAdjIff).mpr ⟨hKP hxK, hE w hw, hne, e, hmem⟩
        exact hno x hxK w (Finset.mem_sdiff.mpr ⟨hE w hw, hwK⟩) hadj
      · push_neg at hx
        exact Finset.mem_union_right _ ((inPi_zero_mono_mem_edgesIn G).mpr
          (fun w hw => Finset.mem_sdiff.mpr ⟨hE w hw, hx w hw⟩))
    · intro he
      rcases Finset.mem_union.mp he with h | h
      · exact G.markEdgesInMono hKP h
      · exact G.markEdgesInMono Finset.sdiff_subset h
  have hdisj : Disjoint (G.edgesIn K) (G.edgesIn (P \ K)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨w, hw⟩ : ∃ w, w ∈ G.ends e :=
      Sym2.ind (f := fun z => ∃ w, w ∈ z) (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (G.ends e)
    have hwK := (inPi_zero_mono_mem_edgesIn G).mp h1 w hw
    have hwS := (inPi_zero_mono_mem_edgesIn G).mp h2 w hw
    exact (Finset.mem_sdiff.mp hwS).2 hwK
  rw [hset]
  exact Finset.card_union_of_disjoint hdisj

-- proof of `markEdgesBetweenDisjEdgesIn` by claude-haiku (fallback, compile round 1)
/-- Edges inside `T` and edges from `T` to a disjoint `Z` are different.
Proof: an edge in both has ends `s(x, y)`, `x ∈ T`, `y ∈ Z`, and all its
ends in `T`, so `y ∈ T ∩ Z`. -/
theorem markEdgesBetweenDisjEdgesIn {T Z : Finset V} (h : Disjoint T Z) :
    Disjoint (G.edgesIn T) (G.edgesBetween T Z) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp h2
  have hyE : y ∈ G.ends e := by
    rw [hxy]
    exact Sym2.mem_mk_right x y
  have hyT := (inPi_zero_mono_mem_edgesIn G).mp h1 y hyE
  exact Finset.disjoint_left.mp h hyT hy

-- proof of `markSdiffUnion` by claude-haiku (fallback, compile round 1)
/-- Finset identity. Proof: `ext x`; `simp only [mem_sdiff, mem_union]`;
use the disjointness and the two inclusions; `tauto`-style. -/
theorem markSdiffUnion {Y' D Z₁ Z₂ : Finset V} (hdisj : Disjoint Y' D) (h₁ : Z₁ ⊆ Y')
    (h₂ : Z₂ ⊆ D) : (Y' ∪ D) \ (Z₁ ∪ Z₂) = (Y' \ Z₁) ∪ (D \ Z₂) := by
  ext x
  have hc1 : x ∈ Y' → x ∉ Z₂ := fun hY hz => Finset.disjoint_left.mp hdisj hY (h₂ hz)
  have hc2 : x ∈ D → x ∉ Z₁ := fun hD hz => Finset.disjoint_left.mp hdisj (h₁ hz) hD
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  tauto

/-! ## Components of unions and of `Y.erase ρ` -/

-- proof of `markCompUnionLeft` by claude-haiku (fallback, compile round 1)
/-- If no edge leaves the component of `v` in `G[P]` towards `Q`, it is also
the component in `G[P ∪ Q]`. Proof: `markCompEq` with `K = G.compVerts P v`:
`K ⊆ P ∪ Q`; `v ∈ K` (`markSelfMem`); connected by `markCompConn`; closure:
if `(G.adjGraph (P ∪ Q)).Adj x y` with `x ∈ K`: if `y ∈ P` then
`(G.adjGraph P).Adj x y` and `markCompClosed`; if `y ∈ Q` then the edge is in
`G.edgesBetween K Q = ∅`, contradiction. -/
theorem markCompUnionLeft {P Q : Finset V} {v : V} (hv : v ∈ P)
    (h : G.edgesBetween (G.compVerts P v) Q = ∅) :
    G.compVerts (P ∪ Q) v = G.compVerts P v := by
  have hKX : G.compVerts P v ⊆ P ∪ Q := fun w hw => Finset.mem_union_left _ (G.markCompSub P v hw)
  refine G.markCompEq hKX (G.markSelfMem hv) G.markCompConn ?_
  intro x hx y hxy
  have hyPQ := ((G.markAdjIff).mp hxy).2.1
  rcases Finset.mem_union.mp hyPQ with hyP | hyQ
  · have hxP := G.markCompSub P v hx
    have hadj := (G.markAdjIff).mpr ⟨hxP, hyP, ((G.markAdjIff).mp hxy).2.2.1, ((G.markAdjIff).mp hxy).2.2.2⟩
    exact G.markCompClosed hx hadj
  · obtain ⟨_, _, _, e, he⟩ := (G.markAdjIff).mp hxy
    have hm : e ∈ G.edgesBetween (G.compVerts P v) Q := (G.markMemEdgesBetween).mpr ⟨x, hx, y, hyQ, he⟩
    rw [h] at hm
    simp at hm

-- proof of `markCompUnionRight` by claude-haiku (fallback, compile round 1)
/-- Mirror of `markCompUnionLeft`. Proof: `rw [union_comm]` and apply it. -/
theorem markCompUnionRight {P Q : Finset V} {v : V} (hv : v ∈ Q)
    (h : G.edgesBetween (G.compVerts Q v) P = ∅) :
    G.compVerts (P ∪ Q) v = G.compVerts Q v := by
  rw [Finset.union_comm]
  exact G.markCompUnionLeft hv h

-- proof of `markCompErase` by claude-haiku (fallback, compile round 1)
/-- Removing a vertex outside the component does not change it. Proof: if
`v ∉ Y` both sides are empty (`markCompNotMem`). Otherwise `markCompEq`
with `X = Y.erase ρ`, `K = G.compVerts Y v`: `K ⊆ Y.erase ρ` since `ρ ∉ K`;
connected (`markCompConn`); closure: an adjacency of `G[Y.erase ρ]` is one of
`G[Y]` (`markAdjMono`), then `markCompClosed`. -/
theorem markCompErase {Y : Finset V} {ρ v : V} (h : ρ ∉ G.compVerts Y v) :
    G.compVerts (Y.erase ρ) v = G.compVerts Y v := by
  by_cases hv : v ∈ Y
  · have hKX : G.compVerts Y v ⊆ Y.erase ρ := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨fun hwr => h ?_, G.markCompSub Y v hw⟩
      rw [← hwr]
      exact hw
    have hcl : ∀ x ∈ G.compVerts Y v, ∀ y, (G.adjGraph (Y.erase ρ)).Adj x y → y ∈ G.compVerts Y v := by
      intro x hx y hxy
      have hadjY : (G.adjGraph Y).Adj x y := G.markAdjMono (Finset.erase_subset ρ Y) hxy
      exact G.markCompClosed hx hadjY
    exact G.markCompEq hKX (G.markSelfMem hv) G.markCompConn hcl
  · rw [G.markCompNotMem hv, G.markCompNotMem (fun hvE => hv (Finset.mem_of_mem_erase hvE))]

-- proof of `markEdgesToRootZero` by claude-haiku (fallback, compile round 1)
/-- No edge joins a component to a vertex `ρ ∈ Y` outside it. Proof:
`card_eq_zero`, `eq_empty_iff_forall_not_mem`; an edge has ends `s(x, ρ)`,
`x ∈ K`; `x ≠ ρ` as `ρ ∉ K`, so `(G.adjGraph Y).Adj x ρ` and
`markCompClosed` puts `ρ` in `K`. -/
theorem markEdgesToRootZero {Y : Finset V} {ρ v : V} (hρ : ρ ∈ Y)
    (h : ρ ∉ G.compVerts Y v) : (G.edgesBetween (G.compVerts Y v) {ρ}).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  ext e
  constructor
  · intro he
    obtain ⟨x, hx, y, hy, he'⟩ := (G.markMemEdgesBetween).mp he
    rw [Finset.mem_singleton] at hy
    rw [hy] at he'
    have hxY := G.markCompSub Y v hx
    have hne : x ≠ ρ := by
      intro hxr
      apply h
      rw [← hxr]
      exact hx
    have hadj : (G.adjGraph Y).Adj x ρ := (G.markAdjIff).mpr ⟨hxY, hρ, hne, e, he'⟩
    exact absurd (G.markCompClosed hx hadj) h
  · intro he
    simp at he

-- proof of `markRootSub` by claude-haiku (fallback, compile round 1)
/-- The component of `ρ` in `G[P ∪ Q]`, when every `P`–`Q` edge has ends
`s(ρ, c)`, lies in the union of the components of `ρ` in `G[P]` and of `c`
in `G[Q]`. Proof: `markCompSubClosed` with `C` that union (`ρ ∈ C` by
`markSelfMem`). Closure for `x ∈ C`, `Adj x y` in `G[P ∪ Q]`:
* `x ∈ comp_P ρ`, `y ∈ P`: `markCompClosed` (adjacency restricts to `P`);
* `x ∈ comp_P ρ`, `y ∈ Q`: the edge lies in `G.edgesBetween P Q`, so
  `s(x, y) = s(ρ, c)`; `x = c` is impossible (`c = y ∈ Q`, `x ∈ P`, so
  `x = y`... use `Sym2.eq_iff` and disjointness); hence `y = c ∈ comp_Q c`;
* `x ∈ comp_Q c`, `y ∈ Q`: `markCompClosed`;
* `x ∈ comp_Q c`, `y ∈ P`: the edge (swapped, `Sym2.eq_swap`) lies in
  `G.edgesBetween P Q`, so `y = ρ ∈ comp_P ρ`. -/
theorem markRootSub {P Q : Finset V} {ρ c : V} (hPQ : Disjoint P Q) (hρ : ρ ∈ P)
    (hends : ∀ e ∈ G.edgesBetween P Q, G.ends e = s(ρ, c)) :
    G.compVerts (P ∪ Q) ρ ⊆ G.compVerts P ρ ∪ G.compVerts Q c := by
  refine G.markCompSubClosed (Finset.mem_union_left _ (G.markSelfMem hρ)) ?_
  intro x hx y hxy
  have hxPQ := ((G.markAdjIff).mp hxy).1
  have hyPQ := ((G.markAdjIff).mp hxy).2.1
  obtain ⟨_, _, hne, e, he⟩ := (G.markAdjIff).mp hxy
  rcases Finset.mem_union.mp hx with hxA | hxB
  · have hxP := G.markCompSub P ρ hxA
    rcases Finset.mem_union.mp hyPQ with hyP | hyQ
    · exact Finset.mem_union_left _ (G.markCompClosed hxA ((G.markAdjIff).mpr ⟨hxP, hyP, hne, e, he⟩))
    · have hm : e ∈ G.edgesBetween P Q := (G.markMemEdgesBetween).mpr ⟨x, hxP, y, hyQ, he⟩
      have heq : s(x, y) = s(ρ, c) := he.symm.trans (hends e hm)
      rcases Sym2.eq_iff.mp heq with ⟨_, hyc⟩ | ⟨_, hyr⟩
      · exact Finset.mem_union_right _ (by rw [← hyc]; exact G.markSelfMem hyQ)
      · exact (Finset.disjoint_left.mp hPQ hρ (by rw [← hyr]; exact hyQ)).elim
  · have hxQ := G.markCompSub Q c hxB
    rcases Finset.mem_union.mp hyPQ with hyP | hyQ
    · have hm : e ∈ G.edgesBetween P Q := (G.markMemEdgesBetween).mpr ⟨y, hyP, x, hxQ, by rw [he, Sym2.eq_swap]⟩
      have heq : s(y, x) = s(ρ, c) := Sym2.eq_swap.trans (he.symm.trans (hends e hm))
      rcases Sym2.eq_iff.mp heq with ⟨hyr, _⟩ | ⟨_, hxr⟩
      · exact Finset.mem_union_left _ (by rw [hyr]; exact G.markSelfMem hρ)
      · exact (Finset.disjoint_left.mp hPQ hρ (by rw [← hxr]; exact hxQ)).elim
    · have hadjQ := (G.markAdjIff).mpr ⟨hxQ, hyQ, hne, e, he⟩
      exact Finset.mem_union_right _ (G.markCompClosed hxB hadjQ)

/-! ## Forests -/

-- proof of `markForestConnBound` by claude-haiku (fallback, compile round 2)
/-- In a forest, a connected set `K` has at most `|K| - 1` edges. Proof:
`inPi_zero_mono G hX hKX : G.InPi 0 K`; apply it at `v ∈ K`; rewrite
`markCompEdgesEq` and `markConnSelfComp`. -/
theorem markForestConnBound {X K : Finset V} (hX : G.InPi 0 X) (hKX : K ⊆ X)
    (hne : K.Nonempty) (hK : ∀ u ∈ K, ∀ u' ∈ K, (G.adjGraph K).Reachable u u') :
    (G.edgesIn K).card + 1 ≤ K.card := by
  obtain ⟨v, hv⟩ := hne
  have hK0 : G.InPi 0 K := inPi_zero_mono G hX hKX
  have h := hK0 v hv
  rw [G.markCompEdgesEq, G.markConnSelfComp hv hK] at h
  simpa using h

-- proof of `markCompTreeBound` by claude-haiku (fallback, compile round 1)
/-- Each component of a forest is a tree. Proof: `hB v hv` and
`markCompEdgesEq`. -/
theorem markCompTreeBound {B : Finset V} (hB : G.InPi 0 B) {v : V} (hv : v ∈ B) :
    (G.edgesIn (G.compVerts B v)).card + 1 ≤ (G.compVerts B v).card := by
  have h := hB v hv
  rw [G.markCompEdgesEq] at h
  omega

-- proof of `markEdgesInsertTwo` by claude-haiku (fallback, compile round 2)
/-- Two distinct edges from `ρ ∉ D` into `D` add two edges. Proof:
`insert e₁ (insert e₂ (G.edgesIn D)) ⊆ G.edgesIn (insert ρ D)`; `e₁`, `e₂` are
not in `G.edgesIn D` because `ρ ∈ G.ends eᵢ` and `ρ ∉ D`; use
`card_insert_of_not_mem` twice and `card_le_card`. -/
theorem markEdgesInsertTwo {D : Finset V} {ρ y₁ y₂ : V} {e₁ e₂ : E} (hρ : ρ ∉ D)
    (hne : e₁ ≠ e₂) (h₁ : G.ends e₁ = s(ρ, y₁)) (h₂ : G.ends e₂ = s(ρ, y₂))
    (hy₁ : y₁ ∈ D) (hy₂ : y₂ ∈ D) :
    (G.edgesIn D).card + 2 ≤ (G.edgesIn (insert ρ D)).card := by
  classical
  have memE : ∀ {X : Finset V} {e : E}, e ∈ G.edgesIn X ↔ ∀ v ∈ G.ends e, v ∈ X := by
    intro X e
    classical
    unfold edgesIn
    simp
  have hin1 : e₁ ∈ G.edgesIn (insert ρ D) := by
    rw [memE]
    intro v hv
    rw [h₁] at hv
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hy₁
  have hin2 : e₂ ∈ G.edgesIn (insert ρ D) := by
    rw [memE]
    intro v hv
    rw [h₂] at hv
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hy₂
  have hsubE : G.edgesIn D ⊆ G.edgesIn (insert ρ D) := fun e he =>
    memE.mpr (fun v hv => Finset.mem_insert_of_mem (memE.mp he v hv))
  have hnD : ∀ e : E, ρ ∈ G.ends e → e ∉ G.edgesIn D := fun e hr he =>
    hρ ((memE.mp he) ρ hr)
  have hr1 : ρ ∈ G.ends e₁ := by
    rw [h₁]
    exact Sym2.mem_mk_left _ _
  have hr2 : ρ ∈ G.ends e₂ := by
    rw [h₂]
    exact Sym2.mem_mk_left _ _
  have hn1 : e₁ ∉ insert e₂ (G.edgesIn D) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hne, hnD e₁ hr1⟩
  have hn2 : e₂ ∉ G.edgesIn D := hnD e₂ hr2
  have hsub : insert e₁ (insert e₂ (G.edgesIn D)) ⊆ G.edgesIn (insert ρ D) := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_insert] at he
    rcases he with h | h | h
    · rw [h]; exact hin1
    · rw [h]; exact hin2
    · exact hsubE h
  have hcard : (insert e₁ (insert e₂ (G.edgesIn D))).card = (G.edgesIn D).card + 2 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2]
  have := Finset.card_le_card hsub
  omega

-- proof of `markForestUnique` by claude-haiku (fallback, compile round 2)
/-- In a forest, at most one edge joins `ρ` to a given component `D` of
`G[Y - ρ]`. Proof: by contradiction `e₁ ≠ e₂`. Let `D = G.compVerts (Y.erase ρ) c`;
`ρ ∉ D` and `D ⊆ Y`. `D` is connected (`markCompConn`) and non-empty, so
`|D| ≤ |E(D)| + 1` (`markCardLeEdges`). `insert ρ D` is connected
(`markConnInsert` with `e₁`, `y₁ ≠ ρ`) and lies in `X`, so
`|E(insert ρ D)| + 1 ≤ |D| + 1` (`markForestConnBound`, `card_insert_of_not_mem`).
`markEdgesInsertTwo` gives `|E(D)| + 2 ≤ |E(insert ρ D)|`. `omega`. -/
theorem markForestUnique {X Y : Finset V} (hX : G.InPi 0 X) (hYX : Y ⊆ X) {ρ c y₁ y₂ : V}
    (hρ : ρ ∈ Y) {e₁ e₂ : E} (h₁ : G.ends e₁ = s(ρ, y₁)) (h₂ : G.ends e₂ = s(ρ, y₂))
    (hy₁ : y₁ ∈ G.compVerts (Y.erase ρ) c) (hy₂ : y₂ ∈ G.compVerts (Y.erase ρ) c) :
    e₁ = e₂ := by
  have hDsub : G.compVerts (Y.erase ρ) c ⊆ Y.erase ρ := G.markCompSub (Y.erase ρ) c
  have hρD : ρ ∉ G.compVerts (Y.erase ρ) c := fun h => (Finset.mem_erase.mp (hDsub h)).1 rfl
  have hρy : ρ ≠ y₁ := fun h => by subst h; exact hρD hy₁
  have hDsubX : G.compVerts (Y.erase ρ) c ⊆ X := fun w hw =>
    hYX (Finset.mem_of_mem_erase (hDsub hw))
  have hDconn : ∀ u ∈ G.compVerts (Y.erase ρ) c, ∀ u' ∈ G.compVerts (Y.erase ρ) c,
      (G.adjGraph (G.compVerts (Y.erase ρ) c)).Reachable u u' := G.markCompConn
  have hDne : (G.compVerts (Y.erase ρ) c).Nonempty := ⟨y₁, hy₁⟩
  have hD1 := G.markCardLeEdges hDne hDconn
  have hins := G.markConnInsert hDconn hy₁ hρy h₁
  have hXins : insert ρ (G.compVerts (Y.erase ρ) c) ⊆ X := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact hYX hρ
    · exact hDsubX hw
  have hI2 := G.markForestConnBound hX hXins (Finset.insert_nonempty _ _) hins
  have hcardI : (insert ρ (G.compVerts (Y.erase ρ) c)).card
      = (G.compVerts (Y.erase ρ) c).card + 1 := Finset.card_insert_of_notMem hρD
  by_contra hne
  have h2 := G.markEdgesInsertTwo hρD hne h₁ h₂ hy₁ hy₂
  omega

-- proof of `markEdgesToRootLe` by claude-haiku (fallback, compile round 1)
/-- In a forest, a component of `G[Y - ρ]` has at most one edge to `ρ`.
Proof: `card_le_one.mpr`; two edges in the set have ends `s(xᵢ, ρ)` with
`xᵢ` in the component; rewrite to `s(ρ, xᵢ)` (`Sym2.eq_swap`) and apply
`markForestUnique` with `c = v`. -/
theorem markEdgesToRootLe {X Y : Finset V} (hX : G.InPi 0 X) (hYX : Y ⊆ X) {ρ : V}
    (hρ : ρ ∈ Y) (v : V) : (G.edgesBetween (G.compVerts (Y.erase ρ) v) {ρ}).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro e₁ he₁ e₂ he₂
  obtain ⟨x₁, hx₁, y₁', hy₁', h₁⟩ := (G.markMemEdgesBetween).mp he₁
  obtain ⟨x₂, hx₂, y₂', hy₂', h₂⟩ := (G.markMemEdgesBetween).mp he₂
  rw [Finset.mem_singleton] at hy₁' hy₂'
  rw [hy₁'] at h₁
  rw [hy₂'] at h₂
  rw [Sym2.eq_swap] at h₁ h₂
  exact G.markForestUnique hX hYX hρ h₁ h₂ hx₁ hx₂

/-! ## `att` -/

-- proof of `markAttMono` by claude-haiku (fallback, compile round 1)
/-- `att` is monotone. Proof: unfold `att`; `card_le_card` of
`markEdgesBetweenMono`. -/
theorem markAttMono (A : Finset V) {P Q : Finset V} (h : P ⊆ Q) : G.att A P ≤ G.att A Q := by
  unfold att
  refine Finset.card_le_card ?_
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
  exact (G.markMemEdgesBetween).mpr ⟨x, h hx, y, hy, hxy⟩

-- proof of `markAttEmpty` by claude-haiku (fallback, compile round 1)
/-- `att ∅ = 0`. Proof: unfold; `markEdgesBetweenEmptyLeft`. -/
theorem markAttEmpty (A : Finset V) : G.att A ∅ = 0 := by
  unfold att
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro e he
  obtain ⟨x, hx, _⟩ := (G.markMemEdgesBetween).mp he
  simp at hx

-- proof of `markAttUnion` by claude-haiku (fallback, compile round 1)
/-- `att` is additive on disjoint sets avoiding `A`. Proof: unfold `att`;
`markEdgesBetweenUnionLeftEq`. -/
theorem markAttUnion (A : Finset V) {P Q : Finset V} (hPQ : Disjoint P Q)
    (hA : Disjoint (P ∪ Q) A) : G.att A (P ∪ Q) = G.att A P + G.att A Q := by
  unfold att
  rw [G.markEdgesBetweenUnionLeftEq hPQ hA]

/-! ## The edge-restricted graph -/

open Classical in
/-- `G` with only the edges of `S`: an edge outside `S` becomes a loop at
`a`. We only use it on vertex sets not containing `a`, where it is the
spanning subgraph with edge set `S`. -/
noncomputable def markSub (S : Finset E) (a : V) : MGraph V E :=
  ⟨fun e => if e ∈ S then G.ends e else s(a, a)⟩

open Classical in
/-- Ends in `markSub`. -/
theorem markSubEnds (S : Finset E) (a : V) (e : E) :
    (G.markSub S a).ends e = if e ∈ S then G.ends e else s(a, a) := by
  rfl

-- proof of `markSubAdj` by claude-haiku (fallback, compile round 1)
/-- Adjacency in `markSub` is adjacency in `G`. Proof: given
`(markSub).ends e = s(u, w)` with `u ≠ w`: if `e ∈ S` it is `G.ends e`; else
`s(a, a) = s(u, w)` forces `u = w` (`Sym2.eq_iff`). -/
theorem markSubAdj (S : Finset E) (a : V) (Y : Finset V) :
    (G.markSub S a).adjGraph Y ≤ G.adjGraph Y := by
  intro u w h
  obtain ⟨hu, hw, huw, e, he⟩ := h
  refine ⟨hu, hw, huw, ?_⟩
  rw [markSubEnds] at he
  split_ifs at he with hS
  · exact ⟨e, he⟩
  · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans h2) huw
    · exact absurd (h2.symm.trans h1) huw

-- proof of `markSubAdjOf` by claude-haiku (fallback, compile round 1)
/-- An edge of `S` gives an adjacency of `markSub`. Proof: `markSubEnds`,
`if_pos he`. -/
theorem markSubAdjOf {S : Finset E} {a : V} {Y : Finset V} {u w : V} {e : E} (he : e ∈ S)
    (hu : u ∈ Y) (hw : w ∈ Y) (huw : u ≠ w) (hends : G.ends e = s(u, w)) :
    ((G.markSub S a).adjGraph Y).Adj u w := by
  refine ⟨hu, hw, huw, e, ?_⟩
  rw [markSubEnds, if_pos he]
  exact hends

/-- Reachability in `markSub` gives reachability in `G`. -/
theorem markSubReach {S : Finset E} {a : V} {Y : Finset V} {u w : V}
    (h : ((G.markSub S a).adjGraph Y).Reachable u w) : (G.adjGraph Y).Reachable u w :=
  h.mono (G.markSubAdj S a Y)

-- proof of `markSubMono` by claude-haiku (fallback, compile round 1)
/-- Reachability in `markSub` is monotone in the edge set and the vertex set.
Proof: `h.mono`; an adjacency for `S`, `Y` is one for `S'`, `Y'` (an edge of
`S` is an edge of `S'`; a loop at `a` cannot be a non-loop adjacency). -/
theorem markSubMono {S S' : Finset E} (hS : S ⊆ S') {a : V} {Y Y' : Finset V} (hY : Y ⊆ Y')
    {u w : V} (h : ((G.markSub S a).adjGraph Y).Reachable u w) :
    ((G.markSub S' a).adjGraph Y').Reachable u w := by
  have hle : (G.markSub S a).adjGraph Y ≤ (G.markSub S' a).adjGraph Y' := by
    intro x z hxz
    obtain ⟨hx, hz, hxz', e, he⟩ := hxz
    refine ⟨hY hx, hY hz, hxz', e, ?_⟩
    rw [markSubEnds] at he ⊢
    by_cases hS0 : e ∈ S
    · rw [if_pos hS0] at he
      rw [if_pos (hS hS0)]
      exact he
    · rw [if_neg hS0] at he
      exfalso
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hxz' (h1.symm.trans h2)
      · exact hxz' (h2.symm.trans h1)
  exact h.mono hle

-- proof of `markSubEdgesIn` by claude-haiku (fallback, compile round 1)
open Classical in
/-- On a set avoiding `a`, the edges of `markSub` inside `Y` are the
`S`-edges of `G` inside `Y`. Proof: `ext e`; `inPi_zero_mono_mem_edgesIn`,
`markSubEnds`; if `e ∉ S` the ends are `s(a, a)` and `a ∉ Y`. -/
theorem markSubEdgesIn {S : Finset E} {a : V} {Y : Finset V} (ha : a ∉ Y) :
    (G.markSub S a).edgesIn Y = (G.edgesIn Y).filter (· ∈ S) := by
  classical
  ext e
  unfold edgesIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, markSubEnds]
  by_cases hS : e ∈ S
  · rw [if_pos hS]
    exact ⟨fun h => ⟨h, hS⟩, fun h => h.1⟩
  · rw [if_neg hS]
    constructor
    · intro h
      exact absurd (h a (Sym2.mem_mk_left a a)) ha
    · intro h
      exact absurd h.2 hS

-- proof of `markSubEdgesBetween` by claude-haiku (fallback, compile round 1)
open Classical in
/-- On sets with `a ∉ Y`, the `markSub` edges between `Y` and `Z` are the
`S`-edges of `G` between them. Proof: `ext e`; `markMemEdgesBetween`,
`markSubEnds`; if `e ∉ S`, `s(a, a) = s(x, y)` gives `x = a ∈ Y`. -/
theorem markSubEdgesBetween {S : Finset E} {a : V} {Y Z : Finset V} (ha : a ∉ Y) :
    (G.markSub S a).edgesBetween Y Z = (G.edgesBetween Y Z).filter (· ∈ S) := by
  classical
  ext e
  unfold edgesBetween
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, markSubEnds]
  by_cases hS : e ∈ S
  · rw [if_pos hS]
    exact ⟨fun h => ⟨h, hS⟩, fun h => h.1⟩
  · rw [if_neg hS]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rcases Sym2.eq_iff.mp hxy with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (show a ∈ Y by rw [h1]; exact hx) ha
      · exact absurd (show a ∈ Y by rw [h2]; exact hx) ha
    · intro h
      exact absurd h.2 hS

-- proof of `markSubEdgesInLe` by claude-haiku (fallback, compile round 2)
/-- Fewer edges inside. Proof: `markSubEdgesIn`, `card_filter_le`. -/
theorem markSubEdgesInLe {S : Finset E} {a : V} {Y : Finset V} (ha : a ∉ Y) :
    ((G.markSub S a).edgesIn Y).card ≤ (G.edgesIn Y).card := by
  classical
  rw [G.markSubEdgesIn ha]
  exact Finset.card_filter_le _ _

-- proof of `markSubEdgesBetweenLe` by claude-haiku (fallback, compile round 2)
/-- Fewer edges between. Proof: `markSubEdgesBetween`, `card_filter_le`. -/
theorem markSubEdgesBetweenLe {S : Finset E} {a : V} {Y Z : Finset V} (ha : a ∉ Y) :
    ((G.markSub S a).edgesBetween Y Z).card ≤ (G.edgesBetween Y Z).card := by
  classical
  rw [G.markSubEdgesBetween ha]
  exact Finset.card_filter_le _ _

-- proof of `markAgreeAdj` by claude-haiku (fallback, compile round 1)
/-- Two multigraphs that agree on every edge except edges with an end
outside `Y` (in both) have the same `adjGraph Y`. Proof: `SimpleGraph.ext`,
`funext`; an adjacency `⟨hu, hw, huw, e, he⟩` of one: if the ends of `e`
differ, `G₁.ends e = s(u, w)` has an end outside `Y`, but `u, w ∈ Y`
(`Sym2.mem_iff`); so the ends agree and `e` witnesses the other adjacency. -/
theorem markAgreeAdj (G₁ G₂ : MGraph V E) (Y : Finset V)
    (h : ∀ e, G₁.ends e = G₂.ends e ∨
      ((∃ u ∈ G₁.ends e, u ∉ Y) ∧ ∃ u ∈ G₂.ends e, u ∉ Y)) :
    G₁.adjGraph Y = G₂.adjGraph Y := by
  ext u w
  constructor
  · rintro ⟨hu, hw, huw, e, he⟩
    rcases h e with heq | ⟨⟨x, hx, hxY⟩, _⟩
    · exact ⟨hu, hw, huw, e, by rw [← heq]; exact he⟩
    · exfalso
      rw [he, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hxY hu
      · exact hxY hw
  · rintro ⟨hu, hw, huw, e, he⟩
    rcases h e with heq | ⟨_, ⟨x, hx, hxY⟩⟩
    · exact ⟨hu, hw, huw, e, by rw [heq]; exact he⟩
    · exfalso
      rw [he, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hxY hu
      · exact hxY hw

-- proof of `markAgreeInPi` by claude-haiku (fallback, compile round 1)
/-- `InPi r Y` only sees the edges inside `Y`. Proof: by `markAgreeAdj` the
components agree (unfold `compVerts`, rewrite); `compEdges` agree because an
edge is inside `Y` for `G₁` iff for `G₂` (if the ends differ, neither is
inside `Y`) and then the ends are equal. Rewrite `h₁ v hv`. -/
theorem markAgreeInPi (G₁ G₂ : MGraph V E) (Y : Finset V) (r : ℕ)
    (h : ∀ e, G₁.ends e = G₂.ends e ∨
      ((∃ u ∈ G₁.ends e, u ∉ Y) ∧ ∃ u ∈ G₂.ends e, u ∉ Y))
    (h₁ : G₁.InPi r Y) : G₂.InPi r Y := by
  have hadj : G₁.adjGraph Y = G₂.adjGraph Y := G₁.markAgreeAdj G₂ Y h
  have hkey : ∀ e, (∀ x ∈ G₁.ends e, x ∈ Y) → G₁.ends e = G₂.ends e := by
    intro e he
    rcases h e with heq | ⟨⟨x, hx, hxY⟩, _⟩
    · exact heq
    · exact absurd (he x hx) hxY
  have hkey' : ∀ e, (∀ x ∈ G₂.ends e, x ∈ Y) → G₁.ends e = G₂.ends e := by
    intro e he
    rcases h e with heq | ⟨_, ⟨x, hx, hxY⟩⟩
    · exact heq
    · exact absurd (he x hx) hxY
  have hiff : ∀ e, (∀ x ∈ G₁.ends e, x ∈ Y) ↔ (∀ x ∈ G₂.ends e, x ∈ Y) := by
    intro e
    constructor
    · intro he
      rw [← hkey e he]
      exact he
    · intro he
      rw [hkey' e he]
      exact he
  have hcv : ∀ v, G₁.compVerts Y v = G₂.compVerts Y v := by
    intro v
    unfold compVerts
    rw [hadj]
  have hce : ∀ v, G₁.compEdges Y v = G₂.compEdges Y v := by
    intro v
    ext e
    unfold compEdges edgesIn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcv v]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(hiff e).mp h1, ?_⟩
      rw [← hkey e h1]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨(hiff e).mpr h1, ?_⟩
      rw [hkey' e h1]
      exact h2
  intro v hv
  have h' := h₁ v hv
  rw [hce v, hcv v] at h'
  exact h'

/-! ## Finite families -/

/-- Index a pairwise disjoint finite family by `Fin m`. -/
theorem markConvert (𝒲 : Finset (Finset V))
    (hp : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, W ≠ W' → Disjoint W W') :
    ∃ (m : ℕ) (W : Fin m → Finset V), m = 𝒲.card ∧ (∀ i, W i ∈ 𝒲) ∧
      (∀ i i', i ≠ i' → Disjoint (W i) (W i')) :=
  ⟨𝒲.card, fun i => (𝒲.equivFin.symm i).1, rfl, fun i => (𝒲.equivFin.symm i).2,
    fun i i' h => hp _ (𝒲.equivFin.symm i).2 _ (𝒲.equivFin.symm i').2
      (fun heq => h (𝒲.equivFin.symm.injective (Subtype.ext heq)))⟩

-- proof of `markWUnionMem` by claude-haiku (fallback, compile round 1)
/-- Witnesses from two disjoint regions. Proof: `mem_union`; each case from
`h'` or `hD`, enlarging the region with `subset_union_left/right`. -/
theorem markWUnionMem {Y' D : Finset V} {𝒲' 𝒲D : Finset (Finset V)} (w : Finset V → ℕ) (q : ℕ)
    (h' : ∀ W ∈ 𝒲', W ⊆ Y' ∧ W.Nonempty ∧
      (∀ u ∈ W, ∀ u' ∈ W, (G.adjGraph W).Reachable u u') ∧ q ≤ w W)
    (hD : ∀ W ∈ 𝒲D, W ⊆ D ∧ W.Nonempty ∧
      (∀ u ∈ W, ∀ u' ∈ W, (G.adjGraph W).Reachable u u') ∧ q ≤ w W) :
    ∀ W ∈ 𝒲' ∪ 𝒲D, W ⊆ Y' ∪ D ∧ W.Nonempty ∧
      (∀ u ∈ W, ∀ u' ∈ W, (G.adjGraph W).Reachable u u') ∧ q ≤ w W := by
  intro W hW
  rcases Finset.mem_union.mp hW with hW | hW
  · obtain ⟨h1, h2, h3, h4⟩ := h' W hW
    exact ⟨fun x hx => Finset.mem_union_left _ (h1 hx), h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hD W hW
    exact ⟨fun x hx => Finset.mem_union_right _ (h1 hx), h2, h3, h4⟩

-- proof of `markWUnionPair` by claude-haiku (fallback, compile round 1)
/-- Pairwise disjointness of the union of two families living in disjoint
regions. Proof: case on `mem_union` for both; mixed cases by
`Disjoint.mono` from `hdisj`. -/
theorem markWUnionPair {Y' D : Finset V} {𝒲' 𝒲D : Finset (Finset V)} (hdisj : Disjoint Y' D)
    (hs' : ∀ W ∈ 𝒲', W ⊆ Y') (hsD : ∀ W ∈ 𝒲D, W ⊆ D)
    (hp' : ∀ W ∈ 𝒲', ∀ W' ∈ 𝒲', W ≠ W' → Disjoint W W')
    (hpD : ∀ W ∈ 𝒲D, ∀ W' ∈ 𝒲D, W ≠ W' → Disjoint W W') :
    ∀ W ∈ 𝒲' ∪ 𝒲D, ∀ W' ∈ 𝒲' ∪ 𝒲D, W ≠ W' → Disjoint W W' := by
  intro W hW W' hW' hne
  rcases Finset.mem_union.mp hW with hW | hW <;> rcases Finset.mem_union.mp hW' with hW' | hW'
  · exact hp' W hW W' hW' hne
  · exact Disjoint.mono (hs' W hW) (hsD W' hW') hdisj
  · exact Disjoint.mono (hsD W hW) (hs' W' hW') hdisj.symm
  · exact hpD W hW W' hW' hne

-- proof of `markWUnionCard` by claude-haiku (fallback, compile round 1)
/-- The two families are disjoint (a common member would be a non-empty
subset of `Y' ∩ D = ∅`), so the cards add. Proof: `card_union_of_disjoint`
with `Finset.disjoint_left`; a common `W` has some `x ∈ W ⊆ Y' ∩ D`. -/
theorem markWUnionCard {Y' D : Finset V} {𝒲' 𝒲D : Finset (Finset V)} (hdisj : Disjoint Y' D)
    (hs' : ∀ W ∈ 𝒲', W ⊆ Y') (hsD : ∀ W ∈ 𝒲D, W ⊆ D) (hne : ∀ W ∈ 𝒲', W.Nonempty) :
    (𝒲' ∪ 𝒲D).card = 𝒲'.card + 𝒲D.card := by
  have hdisjF : Disjoint 𝒲' 𝒲D := by
    rw [Finset.disjoint_left]
    intro W hW1 hW2
    obtain ⟨x, hx⟩ := hne W hW1
    exact Finset.disjoint_left.mp hdisj (hs' W hW1 hx) (hsD W hW2 hx)
  exact Finset.card_union_of_disjoint hdisjF

-- proof of `markWInsert` by claude-haiku (fallback, compile round 1)
/-- Adding a non-empty set disjoint from all members. Proof: `K ∉ 𝒲` (else
`Disjoint K K` makes `K` empty, `disjoint_self`); `card_insert_of_not_mem`;
for pairwise disjointness case on `mem_insert`, using `Disjoint.symm`. -/
theorem markWInsert {𝒲 : Finset (Finset V)} {K : Finset V} (hK : K.Nonempty)
    (hdisj : ∀ W ∈ 𝒲, Disjoint W K) (hp : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, W ≠ W' → Disjoint W W') :
    (∀ W ∈ insert K 𝒲, ∀ W' ∈ insert K 𝒲, W ≠ W' → Disjoint W W') ∧
      (insert K 𝒲).card = 𝒲.card + 1 := by
  have hnot : K ∉ 𝒲 := by
    intro hKW
    have hd := hdisj K hKW
    have h0 : K = ∅ := (Finset.disjoint_self_iff_empty K).mp hd
    exact hK.ne_empty h0
  refine ⟨?_, Finset.card_insert_of_notMem hnot⟩
  intro W hW W' hW' hne
  rw [Finset.mem_insert] at hW hW'
  rcases hW with rfl | hW <;> rcases hW' with rfl | hW'
  · exact absurd rfl hne
  · exact (hdisj W' hW').symm
  · exact hdisj W hW
  · exact hp W hW W' hW' hne

-- proof of `markCount12` by claude-haiku (fallback, compile round 1)
/-- Counting for the root kept or already marked. Proof: `card_union_le`;
case on the two disjunctions; `omega`. -/
theorem markCount12 {Z' ZD : Finset V} {m' mD : ℕ}
    (h' : Z' = ∅ ∨ Z'.card + 1 ≤ 2 * m') (hD : ZD = ∅ ∨ ZD.card + 1 ≤ 2 * mD) :
    Z' ∪ ZD = ∅ ∨ (Z' ∪ ZD).card + 1 ≤ 2 * (m' + mD) := by
  rcases h' with h1 | h1 <;> rcases hD with h2 | h2
  · left
    rw [h1, h2, Finset.union_empty]
  · right
    rw [h1, Finset.empty_union]
    omega
  · right
    rw [h2, Finset.union_empty]
    omega
  · right
    have hu := Finset.card_union_le Z' ZD
    omega

-- proof of `markCount3` by claude-haiku (fallback, compile round 1)
/-- Counting when the root is marked with a new witness. Proof: right
disjunct; `card_insert_le`, `card_union_le`; from the hypotheses
`|Z'| ≤ 2m'` and `|ZD| ≤ 2mD` (`card_empty` in the left cases); `omega`. -/
theorem markCount3 {Z' ZD : Finset V} {m' mD : ℕ} (ρ : V)
    (h' : Z' = ∅ ∨ Z'.card + 1 ≤ 2 * m') (hD : ZD = ∅ ∨ ZD.card + 1 ≤ 2 * mD) :
    insert ρ (Z' ∪ ZD) = ∅ ∨ (insert ρ (Z' ∪ ZD)).card + 1 ≤ 2 * (m' + mD + 1) := by
  right
  have hZ : Z'.card ≤ 2 * m' := by
    rcases h' with h | h
    · rw [h]; simp
    · omega
  have hDc : ZD.card ≤ 2 * mD := by
    rcases hD with h | h
    · rw [h]; simp
    · omega
  have h1 := Finset.card_insert_le ρ (Z' ∪ ZD)
  have hu := Finset.card_union_le Z' ZD
  omega

-- proof of `markCount4` by claude-haiku (fallback, compile round 1)
/-- Counting when the root is marked as a branching vertex (both sides
non-empty). Proof: right disjunct; `card_insert_le`, `card_union_le`; the
left disjuncts are excluded by `hZ'`, `hZD`; `omega`. -/
theorem markCount4 {Z' ZD : Finset V} {m' mD : ℕ} (ρ : V) (hZ' : Z' ≠ ∅) (hZD : ZD ≠ ∅)
    (h' : Z' = ∅ ∨ Z'.card + 1 ≤ 2 * m') (hD : ZD = ∅ ∨ ZD.card + 1 ≤ 2 * mD) :
    insert ρ (Z' ∪ ZD) = ∅ ∨ (insert ρ (Z' ∪ ZD)).card + 1 ≤ 2 * (m' + mD) := by
  right
  have hZ : Z'.card + 1 ≤ 2 * m' := by
    rcases h' with h | h
    · exact absurd h hZ'
    · exact h
  have hDc : ZD.card + 1 ≤ 2 * mD := by
    rcases hD with h | h
    · exact absurd h hZD
    · exact h
  have h1 := Finset.card_insert_le ρ (Z' ∪ ZD)
  have hu := Finset.card_union_le Z' ZD
  omega

/-! ## Arithmetic -/

-- proof of `markPhiArith` by claude-haiku (fallback, compile round 1)
/-- A tree piece. Proof: `q - 1 ≥ wK` by `omega`; then
`wK + eK * (q-1) ≤ (eK + 1) * (q-1) ≤ k * (q-1)` (`Nat.mul_le_mul_right`,
`add_mul`); `nlinarith` also works. -/
theorem markPhiArith (wK eK k q : ℕ) (h₁ : wK + 1 ≤ q) (h₂ : eK + 1 ≤ k) :
    wK + eK * (q - 1) ≤ k * (q - 1) := by
  have hq : wK ≤ q - 1 := by omega
  calc wK + eK * (q - 1) ≤ (q - 1) + eK * (q - 1) := Nat.add_le_add_right hq _
    _ = (eK + 1) * (q - 1) := by ring
    _ ≤ k * (q - 1) := Nat.mul_le_mul_right (q - 1) h₂

/-- The final count of the lifting step. -/
theorem markArith (w₀ t a b a' b' k c₀ c r Q : ℕ) (h1 : w₀ + a * Q ≤ t * Q)
    (h2 : a' + 2 * a ≤ 2 * t) (h3 : t ≤ b + 1) (h4 : b + b' + c₀ ≤ c + a + a')
    (h5 : c + 1 ≤ k + r) (h6 : k ≤ c₀ + 1) (h7 : a ≤ b) (h8 : a' ≤ b') :
    w₀ ≤ (r + 1) * Q ∧ b' ≤ 2 * r + 2 := by
  have ht : t ≤ a + (r + 1) := by omega
  have hm : t * Q ≤ (a + (r + 1)) * Q := Nat.mul_le_mul_right Q ht
  rw [add_mul] at hm
  exact ⟨by omega, by omega⟩

end MGraph

end SubexpDeletion
