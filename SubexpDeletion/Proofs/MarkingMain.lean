module

public import SubexpDeletion.Proofs.MarkingHelpers

@[expose] public section

/-!
# `lem:marking`: the main argument

Proof plan (a variant of the paper's proof that avoids depth orders and
least common ancestors):

1. If `A = ∅` every `att` is `0`; take `m = 0`, `Z = ∅` (`markEmptyA`).
2. Otherwise fix `a ∈ A`. A spanning forest `S` of `F = G[univ \ A]` exists
   (`markSpanning`, grown one vertex at a time with `inPi_zero_insert_pendant`);
   `H = markSub G S a` is that forest as a multigraph.
3. Forest lemma (`markForest`) for `H` with weight `w = G.att A`: by strong
   induction on `|Y|` (`markRec`), for every `Y ⊆ X` and root `ρ ∈ Y`
   there are witnesses `𝒲` and `Z` satisfying `markInv`: witnesses
   connected with weight `≥ q`, `|Z| + 1 ≤ 2|𝒲|` unless `Z = ∅`, every
   component `K` of `H[Y \ Z]` has `w K < q` and at most two `H`-edges to
   `Z`, and the root component has at most one and meets no witness. The
   step splits `Y` along one forest edge `ρ–c` (`markSplit`) into `Y \ D ∋ ρ`
   and `D ∋ c` and combines (`markCombine`): keep `ρ` unmarked if its merged
   component is light with at most one edge to `Z`; else mark `ρ`, with its
   merged component as a new witness if it is heavy.
4. Lifting (`markLiftT`): a component `T` of `F - Z` is a union of
   components of `H[X \ Z]`; counting `|T| - |E_H(T)|` pieces and the
   non-forest edges of the component `C` of `F` (at most `r`) gives
   `att(T) ≤ (r+1)(q-1)` and `|E_F(T, Z)| ≤ 2r + 2`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## The invariant of the rooted recursion -/

/-- Invariant for a region `Y` with root `ρ`, witnesses `𝒲` and marked set `Z`
(for the forest graph `G` and weight `w`). -/
def markInv (w : Finset V → ℕ) (q : ℕ) (Y : Finset V) (ρ : V) (𝒲 : Finset (Finset V))
    (Z : Finset V) : Prop :=
  Z ⊆ Y ∧
  (∀ W ∈ 𝒲, W ⊆ Y ∧ W.Nonempty ∧
    (∀ u ∈ W, ∀ u' ∈ W, (G.adjGraph W).Reachable u u') ∧ q ≤ w W) ∧
  (∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, W ≠ W' → Disjoint W W') ∧
  (Z = ∅ ∨ Z.card + 1 ≤ 2 * 𝒲.card) ∧
  (∀ v ∈ Y \ Z, w (G.compVerts (Y \ Z) v) + 1 ≤ q ∧
    (G.edgesBetween (G.compVerts (Y \ Z) v) Z).card ≤ 2) ∧
  (ρ ∉ Z → (G.edgesBetween (G.compVerts (Y \ Z) ρ) Z).card ≤ 1 ∧
    ∀ W ∈ 𝒲, Disjoint W (G.compVerts (Y \ Z) ρ))

-- proof of `markBaseBig` by claude-haiku (fallback, compile round 1)
/-- Base case, heavy root: mark it, with witness `{ρ}`. Proof: unfold
`markInv`; `Y \ Z = ∅`, so the component conditions are vacuous; `{ρ}` is
connected (`Reachable.refl`); `1 + 1 ≤ 2 * 1`. -/
theorem markBaseBig (w : Finset V → ℕ) (q : ℕ) (ρ : V) (h : q ≤ w {ρ}) :
    G.markInv w q {ρ} ρ {{ρ}} {ρ} := by
  unfold markInv
  refine ⟨subset_refl _, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    rw [Finset.mem_singleton] at hW
    subst hW
    refine ⟨subset_refl _, Finset.singleton_nonempty _, ?_, h⟩
    intro u hu u' hu'
    rw [Finset.mem_singleton] at hu hu'
    subst hu
    subst hu'
    exact SimpleGraph.Reachable.refl _
  · intro W hW W' hW' hne
    rw [Finset.mem_singleton] at hW hW'
    exact absurd (hW.trans hW'.symm) hne
  · right
    simp
  · intro v hv
    simp at hv
  · intro _
    exact absurd (Finset.mem_singleton_self ρ) ‹ρ ∉ ({ρ} : Finset V)›

-- proof of `markBaseSmall` by claude-haiku (fallback, compile round 1)
/-- Base case, light root: nothing marked. Proof: unfold `markInv`;
`{ρ} \ ∅ = {ρ}`, its component at `ρ` is `{ρ}` (`markConnSelfComp`, or
directly); `markEdgesBetweenEmptyRight`; `𝒲 = ∅`. -/
theorem markBaseSmall (w : Finset V → ℕ) (q : ℕ) (ρ : V) (h : w {ρ} + 1 ≤ q) :
    G.markInv w q {ρ} ρ ∅ ∅ := by
  unfold markInv
  have hE : ∀ X : Finset V, (G.edgesBetween X ∅).card = 0 := by
    intro X
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro e he
    obtain ⟨x, hx, y, hy, _⟩ := (G.markMemEdgesBetween).mp he
    simp at hy
  have hK : ∀ u ∈ ({ρ} : Finset V), ∀ u' ∈ ({ρ} : Finset V),
      (G.adjGraph {ρ}).Reachable u u' := by
    intro u hu u' hu'
    rw [Finset.mem_singleton] at hu hu'
    subst hu
    subst hu'
    exact SimpleGraph.Reachable.refl _
  refine ⟨Finset.empty_subset _, ?_, ?_, Or.inl rfl, ?_, ?_⟩
  · intro W hW
    simp at hW
  · intro W hW
    simp at hW
  · intro v hv
    rw [Finset.sdiff_empty] at hv ⊢
    rw [Finset.mem_singleton] at hv
    subst hv
    rw [G.markConnSelfComp (Finset.mem_singleton_self _) hK, hE]
    exact ⟨h, by omega⟩
  · intro _
    exact ⟨by simp [hE], fun W hW => by simp at hW⟩

/-! ## Splitting along a forest edge -/

-- proof of `markSplitAdjEnds` by claude-haiku (fallback, compile round 1)
/-- Every edge from `Y \ D` to `D = G.compVerts (Y.erase ρ) c` starts at `ρ`.
Proof: ends `s(x, y)` with `x ∈ Y \ D`, `y ∈ D`, so `x ≠ y`. If `x ≠ ρ`,
then `x, y ∈ Y.erase ρ` and `(G.adjGraph (Y.erase ρ)).Adj y x` (swap with
`Sym2.eq_swap`), so `x ∈ D` by `markCompClosed`, contradiction. -/
theorem markSplitAdjEnds {Y : Finset V} {ρ c : V} :
    ∀ e ∈ G.edgesBetween (Y \ G.compVerts (Y.erase ρ) c) (G.compVerts (Y.erase ρ) c),
      ∃ y ∈ G.compVerts (Y.erase ρ) c, G.ends e = s(ρ, y) := by
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
  have hxD : x ∉ G.compVerts (Y.erase ρ) c := (Finset.mem_sdiff.mp hx).2
  have hxY : x ∈ Y := (Finset.mem_sdiff.mp hx).1
  have hxρ : x = ρ := by
    by_contra hne
    have hxE : x ∈ Y.erase ρ := Finset.mem_erase.mpr ⟨hne, hxY⟩
    have hDsub : G.compVerts (Y.erase ρ) c ⊆ Y.erase ρ := G.markCompSub (Y.erase ρ) c
    have hyE : y ∈ Y.erase ρ := hDsub hy
    have hne' : y ≠ x := fun h => hxD (by rw [← h]; exact hy)
    have hadj : (G.adjGraph (Y.erase ρ)).Adj y x :=
      ⟨hyE, hxE, hne', e, by rw [Sym2.eq_swap]; exact hxy⟩
    exact hxD (G.markCompClosed hy hadj)
  exact ⟨y, hy, by rw [hxρ] at hxy; exact hxy⟩

-- proof of `markSplitAdj` by claude-haiku (fallback, compile round 1)
/-- Split when `ρ` has a neighbour `c`. Proof: write `D` for the component.
`D ⊆ Y` (`markCompSub`, `erase_subset`); `c ∈ D` (`markSelfMem`,
`mem_erase`); `ρ ∉ D` (`D ⊆ Y.erase ρ`). `e₀` lies in the edge set
(`markMemEdgesBetween`, `ρ ∈ Y \ D`). Every edge `e` of the set has ends
`s(ρ, y)`, `y ∈ D` (`markSplitAdjEnds`), so `e = e₀` by `markForestUnique`.
Hence the set is `⊆ {e₀}` (`card_le_one`) and `G.ends e = G.ends e₀`. -/
theorem markSplitAdj {X Y : Finset V} (hX : G.InPi 0 X) (hYX : Y ⊆ X) {ρ c : V} {e₀ : E}
    (hρ : ρ ∈ Y) (hc : c ∈ Y) (hρc : ρ ≠ c) (he₀ : G.ends e₀ = s(ρ, c)) :
    G.compVerts (Y.erase ρ) c ⊆ Y ∧ c ∈ G.compVerts (Y.erase ρ) c ∧
      ρ ∉ G.compVerts (Y.erase ρ) c ∧
      (G.edgesBetween (Y \ G.compVerts (Y.erase ρ) c) (G.compVerts (Y.erase ρ) c)).card ≤ 1 ∧
      ∀ e ∈ G.edgesBetween (Y \ G.compVerts (Y.erase ρ) c) (G.compVerts (Y.erase ρ) c),
        G.ends e = s(ρ, c) := by
  have hcmem : c ∈ G.compVerts (Y.erase ρ) c :=
    G.markSelfMem (Finset.mem_erase.mpr ⟨Ne.symm hρc, hc⟩)
  have hρD : ρ ∉ G.compVerts (Y.erase ρ) c := fun h =>
    (Finset.mem_erase.mp (G.markCompSub (Y.erase ρ) c h)).1 rfl
  have hall : ∀ e ∈ G.edgesBetween (Y \ G.compVerts (Y.erase ρ) c) (G.compVerts (Y.erase ρ) c),
      e = e₀ := by
    intro e he
    obtain ⟨y, hy, hends⟩ := G.markSplitAdjEnds e he
    exact G.markForestUnique hX hYX hρ hends he₀ hy hcmem
  refine ⟨fun w hw => Finset.mem_of_mem_erase (G.markCompSub (Y.erase ρ) c hw), hcmem, hρD, ?_, ?_⟩
  · exact Finset.card_le_one.mpr (fun a ha b hb => by rw [hall a ha, hall b hb])
  · intro e he
    rw [hall e he]
    exact he₀

-- proof of `markSplitIso` by claude-haiku (fallback, compile round 1)
/-- Split when `ρ` has no neighbour: no edge joins `{ρ} = Y \ Y.erase ρ` to
`Y.erase ρ`. Proof: an edge has ends `s(x, y)` with `x ∈ Y \ Y.erase ρ`, so
`x = ρ`, and `y ∈ Y.erase ρ`, so `hiso` gives `y = ρ`, contradiction. -/
theorem markSplitIso {Y : Finset V} {ρ : V} (hρ : ρ ∈ Y)
    (hiso : ∀ c ∈ Y, ∀ e, G.ends e = s(ρ, c) → c = ρ) :
    G.edgesBetween (Y \ Y.erase ρ) (Y.erase ρ) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
  have hxρ : x = ρ := by
    by_contra hne
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hx).1⟩)
  have hyne : y ≠ ρ := (Finset.mem_erase.mp hy).1
  have hyY : y ∈ Y := (Finset.mem_erase.mp hy).2
  rw [hxρ] at hxy
  exact hyne (hiso y hyY e hxy)

-- proof of `markSplit` by claude-haiku (fallback, compile round 1)
/-- Splitting a region of a forest with at least two vertices. Proof:
`by_cases ∃ c ∈ Y, c ≠ ρ ∧ ∃ e, G.ends e = s(ρ, c)`. Yes: `markSplitAdj`.
No: `D = Y.erase ρ`, `c` any element of it (exists since `Y ≠ {ρ}`:
`Finset.eq_singleton_iff_unique_mem`); `markSplitIso` makes the edge set
empty. -/
theorem markSplit {X Y : Finset V} (hX : G.InPi 0 X) (hYX : Y ⊆ X) {ρ : V} (hρ : ρ ∈ Y)
    (hne : Y ≠ {ρ}) :
    ∃ (D : Finset V) (c : V), D ⊆ Y ∧ c ∈ D ∧ ρ ∉ D ∧
      (G.edgesBetween (Y \ D) D).card ≤ 1 ∧
      ∀ e ∈ G.edgesBetween (Y \ D) D, G.ends e = s(ρ, c) := by
  by_cases hcase : ∃ c ∈ Y, c ≠ ρ ∧ ∃ e, G.ends e = s(ρ, c)
  · obtain ⟨c, hc, hcρ, e₀, he₀⟩ := hcase
    exact ⟨_, c, G.markSplitAdj hX hYX hρ hc (Ne.symm hcρ) he₀⟩
  · have hiso : ∀ c ∈ Y, ∀ e, G.ends e = s(ρ, c) → c = ρ := by
      intro c hc e he
      by_contra hcr
      exact hcase ⟨c, hc, hcr, e, he⟩
    have hc' : ∃ c ∈ Y, c ≠ ρ := by
      by_contra hcon
      push_neg at hcon
      exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hρ, hcon⟩)
    obtain ⟨c, hc, hcρ⟩ := hc'
    have hempty := G.markSplitIso hρ hiso
    refine ⟨Y.erase ρ, c, Finset.erase_subset ρ Y, Finset.mem_erase.mpr ⟨hcρ, hc⟩,
      fun h => (Finset.mem_erase.mp h).1 rfl, ?_, ?_⟩
    · rw [hempty]
      simp
    · intro e he
      rw [hempty] at he
      simp at he

/-! ## Edges across the split

Throughout: `Y'` and `D` are disjoint, `ρ ∈ Y'`, `c ∈ D`, and every edge of
`G.edgesBetween Y' D` has ends `s(ρ, c)`. -/

-- proof of `markCrossZero` by claude-haiku (fallback, compile round 1)
/-- No edge from `K ⊆ Y'` to `Z₂ ⊆ D` unless `ρ ∈ K` and `c ∈ Z₂`. Proof:
`eq_empty_iff_forall_not_mem`; an edge has ends `s(x, y)`, `x ∈ K`, `y ∈ Z₂`;
it lies in `G.edgesBetween Y' D` (`markEdgesBetweenMono`), so
`s(x, y) = s(ρ, c)`; `Sym2.eq_iff`: `x = ρ ∧ y = c` contradicts `h`;
`x = c` contradicts disjointness (`x ∈ Y'`, `c ∈ D`). -/
theorem markCrossZero {Y' D K Z₂ : Finset V} {ρ c : V} (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y')
    (hc : c ∈ D) (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (hK : K ⊆ Y') (hZ : Z₂ ⊆ D) (h : ρ ∉ K ∨ c ∉ Z₂) : G.edgesBetween K Z₂ = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
  have hmem : e ∈ G.edgesBetween Y' D :=
    (G.markMemEdgesBetween).mpr ⟨x, hK hx, y, hZ hy, hxy⟩
  have heq := hends e hmem
  rw [heq] at hxy
  rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h with hnρ | hnc
    · exact hnρ (by rw [h1]; exact hx)
    · exact hnc (by rw [h2]; exact hy)
  · exact Finset.disjoint_left.mp hdisj (hK hx) (by rw [← h2]; exact hc)

-- proof of `markCrossZero'` by claude-haiku (fallback, compile round 1)
/-- Mirror of `markCrossZero` for `K ⊆ D`, `Z₁ ⊆ Y'`. Proof:
`markEdgesBetweenComm` and `markCrossZero`. -/
theorem markCrossZero' {Y' D K Z₁ : Finset V} {ρ c : V} (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y')
    (hc : c ∈ D) (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (hK : K ⊆ D) (hZ : Z₁ ⊆ Y') (h : c ∉ K ∨ ρ ∉ Z₁) : G.edgesBetween K Z₁ = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
  have hmem : e ∈ G.edgesBetween Y' D :=
    (G.markMemEdgesBetween).mpr ⟨y, hZ hy, x, hK hx, by rw [Sym2.eq_swap]; exact hxy⟩
  have heq := hends e hmem
  rw [heq] at hxy
  rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Finset.disjoint_left.mp hdisj hρ (by rw [h1]; exact hK hx)
  · rcases h with hnc | hnρ
    · exact hnc (by rw [h2]; exact hx)
    · exact hnρ (by rw [h1]; exact hy)

-- proof of `markCrossLe` by claude-haiku (fallback, compile round 1)
/-- At most one edge from `K ⊆ D` to `Z ⊆ Y'`. Proof: `markEdgesBetweenComm`,
`markEdgesBetweenMono`, `card_le_card`. -/
theorem markCrossLe {Y' D K Z : Finset V} (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hK : K ⊆ D) (hZ : Z ⊆ Y') : (G.edgesBetween K Z).card ≤ 1 := by
  have hsub : G.edgesBetween K Z ⊆ G.edgesBetween Y' D := by
    intro e he
    obtain ⟨x, hx, y, hy, hxy⟩ := (G.markMemEdgesBetween).mp he
    exact (G.markMemEdgesBetween).mpr ⟨y, hZ hy, x, hK hx, by rw [Sym2.eq_swap]; exact hxy⟩
  exact le_trans (Finset.card_le_card hsub) hcard

-- proof of `markCrossLe'` by claude-haiku (fallback, compile round 1)
/-- At most one edge from `K ⊆ Y'` to `Z ⊆ D`. Proof: `markEdgesBetweenMono`,
`card_le_card`. -/
theorem markCrossLe' {Y' D K Z : Finset V} (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hK : K ⊆ Y') (hZ : Z ⊆ D) : (G.edgesBetween K Z).card ≤ 1 := by
  exact le_trans (Finset.card_le_card (G.markEdgesBetweenMono hK hZ)) hcard

/-! ## Marking the root on the `Y'` side -/

-- proof of `markRootSplitIn` by claude-haiku (fallback, compile round 1)
/-- After marking `ρ`, a piece of the old root component has at most two
edges to `insert ρ Z'`. Proof: `insert ρ Z' = {ρ} ∪ Z'`
(`Finset.insert_eq`), `markEdgesBetweenUnionRight`. The `{ρ}` part is `≤ 1`
by `markEdgesToRootLe`. For the `Z'` part: `G.compVerts (U.erase ρ) v ⊆
G.compVerts U v = G.compVerts U ρ` (`markCompMono`, `markCompEqOfMem hin`),
then `markEdgesBetweenMono`, `card_le_card` and `hroot`. -/
theorem markRootSplitIn {X U Z' : Finset V} (hX : G.InPi 0 X) (hU : U ⊆ X) {ρ v : V}
    (hρ : ρ ∈ U) (hin : ρ ∈ G.compVerts U v)
    (hroot : (G.edgesBetween (G.compVerts U ρ) Z').card ≤ 1) :
    (G.edgesBetween (G.compVerts (U.erase ρ) v) (insert ρ Z')).card ≤ 2 := by
  have h1 : G.compVerts (U.erase ρ) v ⊆ G.compVerts U ρ := by
    rw [G.markCompEqOfMem hin]
    exact G.markCompMono (Finset.erase_subset ρ U) v
  have hA := G.markEdgesToRootLe hX hU hρ v
  have hB : (G.edgesBetween (G.compVerts (U.erase ρ) v) Z').card ≤ 1 :=
    le_trans (Finset.card_le_card (G.markEdgesBetweenMono h1 (subset_refl _))) hroot
  have hC := G.markEdgesBetweenUnionRight (G.compVerts (U.erase ρ) v) {ρ} Z'
  rw [Finset.insert_eq]
  omega

-- proof of `markRootSplitOut` by claude-haiku (fallback, compile round 1)
/-- Components not containing `ρ` are unchanged and get no edge to `ρ`.
Proof: `markCompErase hout`; `insert ρ Z' = {ρ} ∪ Z'`;
`markEdgesBetweenUnionRight`; `markEdgesToRootZero hρ hout`; `hb`. -/
theorem markRootSplitOut {U Z' : Finset V} {ρ v : V} (hρ : ρ ∈ U)
    (hout : ρ ∉ G.compVerts U v) (hb : (G.edgesBetween (G.compVerts U v) Z').card ≤ 2) :
    (G.edgesBetween (G.compVerts (U.erase ρ) v) (insert ρ Z')).card ≤ 2 := by
  rw [G.markCompErase hout, Finset.insert_eq]
  have hC := G.markEdgesBetweenUnionRight (G.compVerts U v) {ρ} Z'
  have h0 := G.markEdgesToRootZero hρ hout
  omega

-- proof of `markInsertRoot` by claude-haiku (fallback, compile round 1)
/-- Marking the root of `Y'` keeps the component bounds. Proof:
`Y' \ insert ρ Z' = (Y' \ Z').erase ρ` (`Finset.sdiff_insert`). For `v` in
it, `v ∈ Y' \ Z'`; weight: `markCompMono (erase_subset ..)` and `hw`, then
`hcomp`. Edges: `by_cases hin : ρ ∈ G.compVerts (Y' \ Z') v`, then
`markRootSplitIn` (with `U = Y' \ Z' ⊆ X`) or `markRootSplitOut` with `hcomp`. -/
theorem markInsertRoot {X Y' Z' : Finset V} (hX : G.InPi 0 X) (hY' : Y' ⊆ X)
    (w : Finset V → ℕ) (hw : ∀ P K, P ⊆ K → w P ≤ w K) (q : ℕ) {ρ : V} (hρ : ρ ∈ Y')
    (hρZ : ρ ∉ Z')
    (hcomp : ∀ v ∈ Y' \ Z', w (G.compVerts (Y' \ Z') v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts (Y' \ Z') v) Z').card ≤ 2)
    (hroot : (G.edgesBetween (G.compVerts (Y' \ Z') ρ) Z').card ≤ 1) :
    ∀ v ∈ Y' \ insert ρ Z', w (G.compVerts (Y' \ insert ρ Z') v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts (Y' \ insert ρ Z') v) (insert ρ Z')).card ≤ 2 := by
  intro v hv
  rw [Finset.sdiff_insert] at hv ⊢
  have hvU : v ∈ Y' \ Z' := Finset.mem_of_mem_erase hv
  have hsub : Y' \ Z' ⊆ X := fun x hx => hY' (Finset.mem_sdiff.mp hx).1
  have hρU : ρ ∈ Y' \ Z' := Finset.mem_sdiff.mpr ⟨hρ, hρZ⟩
  have hmono : G.compVerts ((Y' \ Z').erase ρ) v ⊆ G.compVerts (Y' \ Z') v :=
    G.markCompMono (Finset.erase_subset ρ _) v
  obtain ⟨hcw, hcb⟩ := hcomp v hvU
  have hwle : w (G.compVerts ((Y' \ Z').erase ρ) v) ≤ w (G.compVerts (Y' \ Z') v) := hw _ _ hmono
  refine ⟨by omega, ?_⟩
  by_cases hin : ρ ∈ G.compVerts (Y' \ Z') v
  · exact G.markRootSplitIn hX hsub hρU hin hroot
  · exact G.markRootSplitOut hρU hin hcb

/-! ## Gluing when `ρ` is marked -/

-- proof of `markGlueLeft` by claude-haiku (fallback, compile round 1)
/-- `Y'` side when `ρ ∈ Z''`. Proof: `ρ ∉ K := G.compVerts (Y' \ Z'') v`
(`K ⊆ Y' \ Z''`), so `G.edgesBetween K (D \ ZD) = ∅` and
`G.edgesBetween K ZD = ∅` (`markCrossZero`); `markCompUnionLeft` gives the
component; `markEdgesBetweenUnionRight` and `hY'`. -/
theorem markGlueLeft {Y' D Z'' ZD : Finset V} {ρ c : V} (w : Finset V → ℕ) (q : ℕ)
    (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (hZ'' : Z'' ⊆ Y') (hρZ : ρ ∈ Z'') (hZD : ZD ⊆ D)
    (hY' : ∀ v ∈ Y' \ Z'', w (G.compVerts (Y' \ Z'') v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts (Y' \ Z'') v) Z'').card ≤ 2)
    {v : V} (hv : v ∈ Y' \ Z'') :
    w (G.compVerts ((Y' \ Z'') ∪ (D \ ZD)) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts ((Y' \ Z'') ∪ (D \ ZD)) v) (Z'' ∪ ZD)).card ≤ 2 := by
  have hKsub : G.compVerts (Y' \ Z'') v ⊆ Y' \ Z'' := G.markCompSub (Y' \ Z'') v
  have hKY : G.compVerts (Y' \ Z'') v ⊆ Y' := fun x hx => (Finset.mem_sdiff.mp (hKsub hx)).1
  have hρK : ρ ∉ G.compVerts (Y' \ Z'') v := fun h => (Finset.mem_sdiff.mp (hKsub h)).2 hρZ
  have hZD' : ZD ⊆ D := hZD
  have hE1 : G.edgesBetween (G.compVerts (Y' \ Z'') v) (D \ ZD) = ∅ :=
    G.markCrossZero hdisj hρ hc hends hKY (fun x hx => (Finset.mem_sdiff.mp hx).1) (Or.inl hρK)
  have hE2 : G.edgesBetween (G.compVerts (Y' \ Z'') v) ZD = ∅ :=
    G.markCrossZero hdisj hρ hc hends hKY hZD' (Or.inl hρK)
  rw [G.markCompUnionLeft hv hE1]
  obtain ⟨hw1, hb1⟩ := hY' v hv
  have hU := G.markEdgesBetweenUnionRight (G.compVerts (Y' \ Z'') v) Z'' ZD
  rw [hE2, Finset.card_empty] at hU
  exact ⟨hw1, by omega⟩

-- proof of `markGlueRight` by claude-haiku (fallback, compile round 1)
/-- `D` side when `ρ ∈ Z''`. Proof: `K := G.compVerts (D \ ZD) v ⊆ D`;
`G.edgesBetween K (Y' \ Z'') = ∅` (`markCrossZero'`, `ρ ∉ Y' \ Z''`), so
`markCompUnionRight` gives the component. Edges: `markEdgesBetweenUnionRight`.
If `c ∈ K`: `K = G.compVerts (D \ ZD) c` (`markCompEqOfMem`), `c ∉ ZD`,
`hDroot` gives `≤ 1` and `markCrossLe` gives `≤ 1` for `Z''`. If `c ∉ K`:
the `Z''` part is empty (`markCrossZero'`) and `hDc` gives `≤ 2`. -/
theorem markGlueRight {Y' D Z'' ZD : Finset V} {ρ c : V} (w : Finset V → ℕ) (q : ℕ)
    (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (hZ'' : Z'' ⊆ Y') (hρZ : ρ ∈ Z'') (hZD : ZD ⊆ D)
    (hDc : ∀ v ∈ D \ ZD, w (G.compVerts (D \ ZD) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts (D \ ZD) v) ZD).card ≤ 2)
    (hDroot : c ∉ ZD → (G.edgesBetween (G.compVerts (D \ ZD) c) ZD).card ≤ 1)
    {v : V} (hv : v ∈ D \ ZD) :
    w (G.compVerts ((Y' \ Z'') ∪ (D \ ZD)) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts ((Y' \ Z'') ∪ (D \ ZD)) v) (Z'' ∪ ZD)).card ≤ 2 := by
  have hKsub : G.compVerts (D \ ZD) v ⊆ D \ ZD := G.markCompSub (D \ ZD) v
  have hKD : G.compVerts (D \ ZD) v ⊆ D := fun x hx => (Finset.mem_sdiff.mp (hKsub hx)).1
  have hE1 : G.edgesBetween (G.compVerts (D \ ZD) v) (Y' \ Z'') = ∅ :=
    G.markCrossZero' hdisj hρ hc hends hKD (fun x hx => (Finset.mem_sdiff.mp hx).1)
      (Or.inr (fun h => (Finset.mem_sdiff.mp h).2 hρZ))
  rw [G.markCompUnionRight hv hE1]
  obtain ⟨hw1, hb1⟩ := hDc v hv
  have hU := G.markEdgesBetweenUnionRight (G.compVerts (D \ ZD) v) Z'' ZD
  refine ⟨hw1, ?_⟩
  by_cases hcK : c ∈ G.compVerts (D \ ZD) v
  · have hcomp : G.compVerts (D \ ZD) c = G.compVerts (D \ ZD) v := G.markCompEqOfMem hcK
    have hcZD : c ∉ ZD := fun h => (Finset.mem_sdiff.mp (hKsub hcK)).2 h
    have hr := hDroot hcZD
    rw [hcomp] at hr
    have hz := G.markCrossLe hcard hKD hZ''
    omega
  · have hz : G.edgesBetween (G.compVerts (D \ ZD) v) Z'' = ∅ :=
      G.markCrossZero' hdisj hρ hc hends hKD hZ'' (Or.inl hcK)
    rw [hz, Finset.card_empty] at hU
    omega

/-! ## The merged root component (when `ρ ∉ Z'`) -/

-- proof of `markRootKcDisj` by claude-haiku (fallback, compile round 1)
/-- If `c` is marked its component is empty, otherwise use the hypothesis.
Proof: `by_cases c ∈ ZD`; if so `c ∉ D \ ZD` and `markCompNotMem`. -/
theorem markRootKcDisj {D ZD : Finset V} {c : V} {𝒲D : Finset (Finset V)}
    (h : c ∉ ZD → ∀ W ∈ 𝒲D, Disjoint W (G.compVerts (D \ ZD) c)) :
    ∀ W ∈ 𝒲D, Disjoint W (G.compVerts (D \ ZD) c) := by
  intro W hW
  by_cases hc : c ∈ ZD
  · have h0 : G.compVerts (D \ ZD) c = ∅ :=
      G.markCompNotMem (fun h' => (Finset.mem_sdiff.mp h').2 hc)
    rw [h0]
    simp
  · exact h hc W hW

-- proof of `markRootDisj` by claude-haiku (fallback, compile round 1)
/-- Disjointness from all witnesses. Proof: for `W ∈ 𝒲'`, `Disjoint W Kρ` and
`Disjoint W Kc` (as `W ⊆ Y'`, `Kc ⊆ D`); for `W ∈ 𝒲D` symmetric; then
`Disjoint.mono_right hK` and `disjoint_union_right`. -/
theorem markRootDisj {Y' D K Kρ Kc : Finset V} {𝒲' 𝒲D : Finset (Finset V)}
    (hdisj : Disjoint Y' D) (hK : K ⊆ Kρ ∪ Kc) (hKρ : Kρ ⊆ Y') (hKc : Kc ⊆ D)
    (h𝒲' : ∀ W ∈ 𝒲', W ⊆ Y' ∧ Disjoint W Kρ) (h𝒲D : ∀ W ∈ 𝒲D, W ⊆ D ∧ Disjoint W Kc) :
    ∀ W ∈ 𝒲' ∪ 𝒲D, Disjoint W K := by
  intro W hW
  rw [Finset.mem_union] at hW
  rcases hW with hW | hW
  · obtain ⟨hWY, hWK⟩ := h𝒲' W hW
    have hWKc : Disjoint W Kc := Disjoint.mono_left hWY (Disjoint.mono_right hKc hdisj)
    exact Disjoint.mono_right hK (Finset.disjoint_union_right.mpr ⟨hWK, hWKc⟩)
  · obtain ⟨hWD, hWKc⟩ := h𝒲D W hW
    have hWKρ : Disjoint W Kρ := Disjoint.mono_left hWD (Disjoint.mono_right hKρ hdisj.symm)
    exact Disjoint.mono_right hK (Finset.disjoint_union_right.mpr ⟨hWKρ, hWKc⟩)

-- proof of `markRootEdgesD` by claude-haiku (fallback, compile round 1)
/-- The `ZD` part of the edges of the merged root component. Proof: if
`ZD = ∅` both are `0` (`markEdgesBetweenEmptyRight`). Else if `c ∈ ZD`: the
component of `c` in `D \ ZD` is empty (`markCompNotMem`,
`markEdgesBetweenEmptyLeft`) and the first term is `≤ 1` (`markCrossLe'`).
If `c ∉ ZD`: the first term is `0` (`markCrossZero`, `c ∉ ZD`), the second
`≤ 1` by `hroot`. -/
theorem markRootEdgesD {Y' D ZD P₀ : Finset V} {ρ c : V} (hdisj : Disjoint Y' D)
    (hρ : ρ ∈ Y') (hc : c ∈ D) (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (hcard : (G.edgesBetween Y' D).card ≤ 1) (hZD : ZD ⊆ D) (hP₀ : P₀ ⊆ Y')
    (hroot : c ∉ ZD → (G.edgesBetween (G.compVerts (D \ ZD) c) ZD).card ≤ 1) :
    (G.edgesBetween P₀ ZD).card + (G.edgesBetween (G.compVerts (D \ ZD) c) ZD).card ≤
      if ZD = ∅ then 0 else 1 := by
  by_cases hZ : ZD = ∅
  · subst hZ
    simp [G.markEdgesBetweenEmptyRight]
  · rw [if_neg hZ]
    by_cases hcZ : c ∈ ZD
    · have h0 : G.compVerts (D \ ZD) c = ∅ :=
        G.markCompNotMem (fun h' => (Finset.mem_sdiff.mp h').2 hcZ)
      have hle : (G.edgesBetween P₀ ZD).card ≤ 1 := G.markCrossLe' hcard hP₀ hZD
      rw [h0, G.markEdgesBetweenEmptyLeft, Finset.card_empty]
      omega
    · have hE := G.markCrossZero hdisj hρ hc hends hP₀ hZD (Or.inr hcZ)
      have := hroot hcZ
      rw [hE, Finset.card_empty]
      omega

-- proof of `markRootEdges` by claude-haiku (fallback, compile round 1)
/-- Edges of the merged root component. Proof: with `Kρ = G.compVerts (Y' \ Z') ρ`,
`Kc = G.compVerts (D \ ZD) c`: mono to `Kρ ∪ Kc`, then
`markEdgesBetweenUnionLeft` and `markEdgesBetweenUnionRight` give four terms.
`|E(Kρ, Z')| ≤ if Z' = ∅ then 0 else 1` (`hrootY`, `markEdgesBetweenEmptyRight`);
`|E(Kc, Z')| = 0` (`markCrossZero'`, `ρ ∉ Z'`); the two `ZD` terms by
`markRootEdgesD` with `P₀ = Kρ`. `split_ifs; omega`. -/
theorem markRootEdges {Y' D Z' ZD K : Finset V} {ρ c : V} (hdisj : Disjoint Y' D)
    (hρ : ρ ∈ Y') (hc : c ∈ D) (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (hcard : (G.edgesBetween Y' D).card ≤ 1) (hZ' : Z' ⊆ Y') (hZD : ZD ⊆ D) (hρZ : ρ ∉ Z')
    (hK : K ⊆ G.compVerts (Y' \ Z') ρ ∪ G.compVerts (D \ ZD) c)
    (hrootY : (G.edgesBetween (G.compVerts (Y' \ Z') ρ) Z').card ≤ 1)
    (hrootD : c ∉ ZD → (G.edgesBetween (G.compVerts (D \ ZD) c) ZD).card ≤ 1) :
    (G.edgesBetween K (Z' ∪ ZD)).card ≤ (if Z' = ∅ then 0 else 1) + (if ZD = ∅ then 0 else 1) := by
  have hKc_D : G.compVerts (D \ ZD) c ⊆ D := fun x hx => (Finset.mem_sdiff.mp (G.markCompSub (D \ ZD) c hx)).1
  have hKρY : G.compVerts (Y' \ Z') ρ ⊆ Y' := fun x hx => (Finset.mem_sdiff.mp (G.markCompSub (Y' \ Z') ρ hx)).1
  have hmono := Finset.card_le_card (G.markEdgesBetweenMono hK (subset_refl (Z' ∪ ZD)))
  have hU1 := G.markEdgesBetweenUnionLeft (G.compVerts (Y' \ Z') ρ) (G.compVerts (D \ ZD) c) (Z' ∪ ZD)
  have hU2 := G.markEdgesBetweenUnionRight (G.compVerts (Y' \ Z') ρ) Z' ZD
  have hU3 := G.markEdgesBetweenUnionRight (G.compVerts (D \ ZD) c) Z' ZD
  have hE := G.markCrossZero' hdisj hρ hc hends hKc_D hZ' (Or.inr hρZ)
  rw [hE, Finset.card_empty] at hU3
  have ha : (G.edgesBetween (G.compVerts (Y' \ Z') ρ) Z').card ≤ (if Z' = ∅ then 0 else 1) := by
    by_cases hz : Z' = ∅
    · simp [hz, G.markEdgesBetweenEmptyRight]
    · rw [if_neg hz]
      exact hrootY
  have hd := G.markRootEdgesD hdisj hρ hc hends hcard hZD hKρY hrootD
  omega

-- proof of `markRootFacts` by claude-haiku (fallback, compile round 1)
/-- Facts about the merged root component `K` of `(Y' ∪ D) \ (Z' ∪ ZD)`.
Proof: unfold both invariants. `ρ ∈ (Y' ∪ D) \ (Z' ∪ ZD)` (`ρ ∉ ZD ⊆ D`).
`K ⊆ Y' ∪ D` (`markCompSub`, `sdiff_subset`), `ρ ∈ K` (`markSelfMem`),
connected (`markCompConn`). Rewrite with `markSdiffUnion`; `markRootSub`
(edges between the two parts are in `G.edgesBetween Y' D` by
`markEdgesBetweenMono`) gives `K ⊆ Kρ ∪ Kc`; then `markRootDisj` (with
`markRootKcDisj`) and `markRootEdges`. -/
theorem markRootFacts {Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (q : ℕ) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) (hρZ : ρ ∉ Z') :
    G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ ⊆ Y' ∪ D ∧
      ρ ∈ G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ ∧
      (∀ u ∈ G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ, ∀ u' ∈ G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ,
        (G.adjGraph (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ)).Reachable u u') ∧
      (∀ W ∈ 𝒲' ∪ 𝒲D, Disjoint W (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ)) ∧
      (G.edgesBetween (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) (Z' ∪ ZD)).card ≤
        (if Z' = ∅ then 0 else 1) + (if ZD = ∅ then 0 else 1) := by
  obtain ⟨hZ'sub, hW1, -, -, -, hρ1⟩ := h₁
  obtain ⟨hZDsub, hW2, -, -, -, hρ2⟩ := h₂
  obtain ⟨hedgeY, hdisjY⟩ := hρ1 hρZ
  have hsd : (Y' ∪ D) \ (Z' ∪ ZD) = (Y' \ Z') ∪ (D \ ZD) := markSdiffUnion hdisj hZ'sub hZDsub
  rw [hsd]
  have hρY : ρ ∈ Y' \ Z' := Finset.mem_sdiff.mpr ⟨hρ, hρZ⟩
  have hρU : ρ ∈ (Y' \ Z') ∪ (D \ ZD) := Finset.mem_union_left _ hρY
  have hdisjPQ : Disjoint (Y' \ Z') (D \ ZD) :=
    Disjoint.mono (fun x hx => (Finset.mem_sdiff.mp hx).1) (fun x hx => (Finset.mem_sdiff.mp hx).1) hdisj
  have hends' : ∀ e ∈ G.edgesBetween (Y' \ Z') (D \ ZD), G.ends e = s(ρ, c) :=
    fun e he => hends e (G.markEdgesBetweenMono (fun x hx => (Finset.mem_sdiff.mp hx).1)
      (fun x hx => (Finset.mem_sdiff.mp hx).1) he)
  have hK := G.markRootSub hdisjPQ hρY hends'
  have hKρY : G.compVerts (Y' \ Z') ρ ⊆ Y' := fun x hx => (Finset.mem_sdiff.mp (G.markCompSub (Y' \ Z') ρ hx)).1
  have hKcD : G.compVerts (D \ ZD) c ⊆ D := fun x hx => (Finset.mem_sdiff.mp (G.markCompSub (D \ ZD) c hx)).1
  have hKsub : G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ ⊆ Y' ∪ D := by
    intro x hx
    rcases Finset.mem_union.mp (hK hx) with h | h
    · exact Finset.mem_union_left _ (hKρY h)
    · exact Finset.mem_union_right _ (hKcD h)
  have hdisjW : ∀ W ∈ 𝒲' ∪ 𝒲D, Disjoint W (G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ) := by
    refine markRootDisj hdisj hK hKρY hKcD (fun W hW => ⟨(hW1 W hW).1, hdisjY W hW⟩)
      (fun W hW => ⟨(hW2 W hW).1, G.markRootKcDisj (fun h => (hρ2 h).2) W hW⟩)
  refine ⟨hKsub, G.markSelfMem hρU, G.markCompConn, hdisjW, ?_⟩
  exact G.markRootEdges hdisj hρ hc hends hcard hZ'sub hZDsub hρZ hK hedgeY (fun h => (hρ2 h).1)

/-! ## Components when `ρ` stays unmarked -/

-- proof of `markC2Left` by claude-haiku (fallback, compile round 1)
/-- A `Y'`-side component other than the root one. Proof: `ρ ∉ K :=
G.compVerts (Y' \ Z') v` (else `v ∈ G.compVerts (Y' \ Z') ρ` by
`markMemCompSymm`, which is inside the merged root component by
`markCompMono subset_union_left`). So `G.edgesBetween K (D \ ZD) = ∅` and
`G.edgesBetween K ZD = ∅` (`markCrossZero`); `markCompUnionLeft`; bounds from
`hY'` and `markEdgesBetweenUnionRight`. -/
theorem markC2Left {Y' D Z' ZD : Finset V} {ρ c : V} (w : Finset V → ℕ) (q : ℕ)
    (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c)) (hZ' : Z' ⊆ Y') (hZD : ZD ⊆ D)
    (hY' : ∀ v ∈ Y' \ Z', w (G.compVerts (Y' \ Z') v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts (Y' \ Z') v) Z').card ≤ 2)
    {v : V} (hv : v ∈ Y' \ Z') (hvK : v ∉ G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ) :
    w (G.compVerts ((Y' \ Z') ∪ (D \ ZD)) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts ((Y' \ Z') ∪ (D \ ZD)) v) (Z' ∪ ZD)).card ≤ 2 := by
  have hKsub := G.markCompSub (Y' \ Z') v
  have hKY : G.compVerts (Y' \ Z') v ⊆ Y' := fun x hx => (Finset.mem_sdiff.mp (hKsub hx)).1
  have hρK : ρ ∉ G.compVerts (Y' \ Z') v := by
    intro h
    apply hvK
    exact G.markCompMono (fun x hx => Finset.mem_union_left _ hx) ρ (G.markMemCompSymm h hv)
  have hE1 : G.edgesBetween (G.compVerts (Y' \ Z') v) (D \ ZD) = ∅ :=
    G.markCrossZero hdisj hρ hc hends hKY (fun x hx => (Finset.mem_sdiff.mp hx).1) (Or.inl hρK)
  have hE2 : G.edgesBetween (G.compVerts (Y' \ Z') v) ZD = ∅ :=
    G.markCrossZero hdisj hρ hc hends hKY hZD (Or.inl hρK)
  rw [G.markCompUnionLeft hv hE1]
  obtain ⟨hw1, hb1⟩ := hY' v hv
  have hU := G.markEdgesBetweenUnionRight (G.compVerts (Y' \ Z') v) Z' ZD
  rw [hE2, Finset.card_empty] at hU
  exact ⟨hw1, by omega⟩

-- proof of `markC2RightNoEdge` by claude-haiku (fallback, compile round 2)
/-- A `D`-side component outside the merged root component has no edge to
`Y' \ Z'`. Proof: by contradiction, an edge with ends `s(x, y)`,
`x ∈ G.compVerts (D \ ZD) v`, `y ∈ Y' \ Z'`, lies (swapped) in
`G.edgesBetween Y' D`, so `y = ρ`, `x = c`. Then in
`U = (Y' \ Z') ∪ (D \ ZD)`, `(G.adjGraph U).Adj ρ c` (`ρ ≠ c` by
disjointness), so `c ∈ G.compVerts U ρ` (`markCompClosed`, `markSelfMem`),
`v ∈ G.compVerts (D \ ZD) c ⊆ G.compVerts U c = G.compVerts U ρ`
(`markMemCompSymm`, `markCompMono`, `markCompEqOfMem`), contradicting `hvK`. -/
theorem markC2RightNoEdge {Y' D Z' ZD : Finset V} {ρ c : V} (hdisj : Disjoint Y' D)
    (hρ : ρ ∈ Y') (hc : c ∈ D) (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (hρZ : ρ ∉ Z') {v : V} (hv : v ∈ D \ ZD)
    (hvK : v ∉ G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ) :
    G.edgesBetween (G.compVerts (D \ ZD) v) (Y' \ Z') = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := G.markMemEdgesBetween.mp he
  have hxDZ : x ∈ D \ ZD := G.markCompSub (D \ ZD) v hx
  have hxD : x ∈ D := (Finset.mem_sdiff.mp hxDZ).1
  have hyY : y ∈ Y' := (Finset.mem_sdiff.mp hy).1
  have hxy' : G.ends e = s(y, x) := hxy.trans Sym2.eq_swap
  have hmem : e ∈ G.edgesBetween Y' D := G.markMemEdgesBetween.mpr ⟨y, hyY, x, hxD, hxy'⟩
  have hsE := hends e hmem
  rw [hxy'] at hsE
  rcases Sym2.eq_iff.mp hsE with ⟨hyρ, hxc⟩ | ⟨hyc, hxρ⟩
  · have hρU : ρ ∈ (Y' \ Z') ∪ (D \ ZD) := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hρ, hρZ⟩)
    have hcU : c ∈ (Y' \ Z') ∪ (D \ ZD) := Finset.mem_union_right _ (hxc ▸ hxDZ)
    have hne : ρ ≠ c := by
      rintro rfl
      exact Finset.disjoint_left.mp hdisj hρ hc
    have hadj : (G.adjGraph ((Y' \ Z') ∪ (D \ ZD))).Adj ρ c :=
      G.markAdjIff.mpr ⟨hρU, hcU, hne, e, hends e hmem⟩
    have hcK : c ∈ G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ := G.markCompClosed (G.markSelfMem hρU) hadj
    have hcomp : v ∈ G.compVerts (D \ ZD) c := by
      rw [← hxc]
      exact G.markMemCompSymm hx hv
    have hsubD : D \ ZD ⊆ (Y' \ Z') ∪ (D \ ZD) := fun z hz => Finset.mem_union_right _ hz
    have hfin : v ∈ G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ := by
      rw [← G.markCompEqOfMem hcK]
      exact G.markCompMono hsubD c hcomp
    exact absurd hfin hvK
  · exact Finset.disjoint_left.mp hdisj hρ (hxρ ▸ hxD)

-- proof of `markC2Right` by claude-haiku (fallback, compile round 1)
/-- A `D`-side component other than the merged root one. Proof:
`markC2RightNoEdge` and `markCompUnionRight` give the component; weight
from `hD`; edges: `markEdgesBetweenUnionRight`, the `Z'` part is empty by
`markCrossZero'` (`ρ ∉ Z'`), the `ZD` part `≤ 2` by `hD`. -/
theorem markC2Right {Y' D Z' ZD : Finset V} {ρ c : V} (w : Finset V → ℕ) (q : ℕ)
    (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c)) (hZ' : Z' ⊆ Y') (hZD : ZD ⊆ D)
    (hρZ : ρ ∉ Z')
    (hD : ∀ v ∈ D \ ZD, w (G.compVerts (D \ ZD) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts (D \ ZD) v) ZD).card ≤ 2)
    {v : V} (hv : v ∈ D \ ZD) (hvK : v ∉ G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ) :
    w (G.compVerts ((Y' \ Z') ∪ (D \ ZD)) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts ((Y' \ Z') ∪ (D \ ZD)) v) (Z' ∪ ZD)).card ≤ 2 := by
  have hK0 := G.markC2RightNoEdge hdisj hρ hc hends hρZ hv hvK
  have hcompE : G.compVerts ((Y' \ Z') ∪ (D \ ZD)) v = G.compVerts (D \ ZD) v :=
    G.markCompUnionRight hv hK0
  rw [hcompE]
  obtain ⟨hw1, hb1⟩ := hD v hv
  have hKD : G.compVerts (D \ ZD) v ⊆ D := fun x hx => (Finset.mem_sdiff.mp (G.markCompSub (D \ ZD) v hx)).1
  have hE : G.edgesBetween (G.compVerts (D \ ZD) v) Z' = ∅ :=
    G.markCrossZero' hdisj hρ hc hends hKD hZ' (Or.inr hρZ)
  have hU := G.markEdgesBetweenUnionRight (G.compVerts (D \ ZD) v) Z' ZD
  rw [hE, Finset.card_empty] at hU
  exact ⟨hw1, by omega⟩

-- proof of `markCompKeep` by claude-haiku (fallback, compile round 1)
/-- All components when `ρ` stays unmarked. Proof: unfold invariants;
rewrite with `markSdiffUnion` everywhere. For `v` in the union: if `v` is in
the root component `K`, then its component is `K` (`markCompEqOfMem`) and
`hkeep` gives the bounds (`1 ≤ 2`); otherwise `mem_union` and
`markC2Left` / `markC2Right`. -/
theorem markCompKeep {Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (q : ℕ) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) (hρZ : ρ ∉ Z')
    (hkeep : (G.edgesBetween (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) (Z' ∪ ZD)).card ≤ 1 ∧
      w (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) + 1 ≤ q) :
    ∀ v ∈ (Y' ∪ D) \ (Z' ∪ ZD), w (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) v) (Z' ∪ ZD)).card ≤ 2 := by
  obtain ⟨hZ'sub, -, -, -, hY', -⟩ := h₁
  obtain ⟨hZDsub, -, -, -, hD, -⟩ := h₂
  rw [markSdiffUnion hdisj hZ'sub hZDsub] at hkeep ⊢
  intro v hv
  by_cases hvK : v ∈ G.compVerts ((Y' \ Z') ∪ (D \ ZD)) ρ
  · rw [G.markCompEqOfMem hvK]
    exact ⟨hkeep.2, by have h := hkeep.1; omega⟩
  · rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact G.markC2Left w q hdisj hρ hc hends hZ'sub hZDsub hY' hv1 hvK
    · exact G.markC2Right w q hdisj hρ hc hends hZ'sub hZDsub hρZ hD hv2 hvK

-- proof of `markCompIns` by claude-haiku (fallback, compile round 1)
/-- All components when `ρ` is newly marked. Proof: unfold invariants;
`insert ρ (Z' ∪ ZD) = insert ρ Z' ∪ ZD` (`Finset.insert_union`);
`markSdiffUnion` with `insert ρ Z' ⊆ Y'`; `markInsertRoot` (with `Y' ⊆ X`
from `hsub`) gives the `Y'`-side bounds for `insert ρ Z'`; then
`markGlueLeft` / `markGlueRight` with `Z'' = insert ρ Z'`. -/
theorem markCompIns {X Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (hw : ∀ P K, P ⊆ K → w P ≤ w K) (q : ℕ) (hX : G.InPi 0 X)
    (hsub : Y' ∪ D ⊆ X) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) (hρZ : ρ ∉ Z') :
    ∀ v ∈ (Y' ∪ D) \ insert ρ (Z' ∪ ZD),
      w (G.compVerts ((Y' ∪ D) \ insert ρ (Z' ∪ ZD)) v) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts ((Y' ∪ D) \ insert ρ (Z' ∪ ZD)) v)
        (insert ρ (Z' ∪ ZD))).card ≤ 2 := by
  obtain ⟨hZ'sub, -, -, -, hY', hρ1⟩ := h₁
  obtain ⟨hZDsub, -, -, -, hD, hρ2⟩ := h₂
  have hY'sub : Y' ⊆ X := fun x hx => hsub (Finset.mem_union_left _ hx)
  have hρZ'' : ρ ∈ insert ρ Z' := Finset.mem_insert_self ρ Z'
  have hZ''sub : insert ρ Z' ⊆ Y' := Finset.insert_subset_iff.mpr ⟨hρ, hZ'sub⟩
  have hYins := G.markInsertRoot hX hY'sub w hw q hρ hρZ hY' (hρ1 hρZ).1
  have hins : insert ρ (Z' ∪ ZD) = insert ρ Z' ∪ ZD := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto
  rw [hins, markSdiffUnion hdisj hZ''sub hZDsub]
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · exact G.markGlueLeft w q hdisj hρ hc hends hZ''sub hρZ'' hZDsub hYins h
  · exact G.markGlueRight w q hdisj hρ hc hcard hends hZ''sub hρZ'' hZDsub hD (fun h => (hρ2 h).1) h

/-! ## The four combination cases -/

-- proof of `markCombine1` by claude-haiku (fallback, compile round 1)
/-- `ρ` already marked in `Y'`. Proof: unfold `markInv`. `Z' ∪ ZD ⊆ Y' ∪ D`;
witnesses `markWUnionMem`, `markWUnionPair`; count: `markWUnionCard` and
`markCount12`; components: `markSdiffUnion`, then `markGlueLeft` (with
`Z'' = Z'`) / `markGlueRight`; root: vacuous as `ρ ∈ Z' ∪ ZD`. -/
theorem markCombine1 {Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (q : ℕ) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) (hρZ : ρ ∈ Z') :
    G.markInv w q (Y' ∪ D) ρ (𝒲' ∪ 𝒲D) (Z' ∪ ZD) := by
  unfold markInv
  have h1 := h₁
  have h2 := h₂
  obtain ⟨hZ'sub, hW1, hp1, hc1, hY1, -⟩ := h1
  obtain ⟨hZDsub, hW2, hp2, hc2, hD2, hρ2⟩ := h2
  have hZ'ne : Z' ≠ ∅ := Finset.ne_empty_of_mem hρZ
  have hcardU : (𝒲' ∪ 𝒲D).card = 𝒲'.card + 𝒲D.card :=
    markWUnionCard hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1)
      (fun W hW => (hW1 W hW).2.1)
  refine ⟨Finset.union_subset_union hZ'sub hZDsub, G.markWUnionMem w q hW1 hW2,
    markWUnionPair hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1) hp1 hp2, ?_, ?_, ?_⟩
  · right
    rw [hcardU]
    have hle := Finset.card_union_le Z' ZD
    rcases hc1 with h | h
    · exact absurd h hZ'ne
    rcases hc2 with h' | h'
    · rw [h', Finset.union_empty]
      omega
    · omega
  · intro v hv
    rw [markSdiffUnion hdisj hZ'sub hZDsub] at hv ⊢
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact G.markGlueLeft w q hdisj hρ hc hends hZ'sub hρZ hZDsub hY1 hv1
    · exact G.markGlueRight w q hdisj hρ hc hcard hends hZ'sub hρZ hZDsub hD2
        (fun h => (hρ2 h).1) hv2
  · intro h
    exact absurd (Finset.mem_union_left _ hρZ) h

-- proof of `markCombine2` by claude-haiku (fallback, compile round 1)
/-- `ρ` stays unmarked. Proof: unfold `markInv`; witnesses and count as in
`markCombine1` (`markCount12`); components `markCompKeep`; root: `hkeep.1`
and the disjointness part of `markRootFacts`. -/
theorem markCombine2 {Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (q : ℕ) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) (hρZ : ρ ∉ Z')
    (hkeep : (G.edgesBetween (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) (Z' ∪ ZD)).card ≤ 1 ∧
      w (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) + 1 ≤ q) :
    G.markInv w q (Y' ∪ D) ρ (𝒲' ∪ 𝒲D) (Z' ∪ ZD) := by
  unfold markInv
  have h1 := h₁
  have h2 := h₂
  obtain ⟨hZ'sub, hW1, hp1, hc1, -, -⟩ := h1
  obtain ⟨hZDsub, hW2, hp2, hc2, -, -⟩ := h2
  have hcardU : (𝒲' ∪ 𝒲D).card = 𝒲'.card + 𝒲D.card :=
    markWUnionCard hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1)
      (fun W hW => (hW1 W hW).2.1)
  refine ⟨Finset.union_subset_union hZ'sub hZDsub, G.markWUnionMem w q hW1 hW2,
    markWUnionPair hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1) hp1 hp2, ?_, ?_, ?_⟩
  · rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
    · left
      simp [h1', h2']
    · right
      rw [h1', Finset.empty_union, hcardU]
      omega
    · right
      rw [h2', Finset.union_empty, hcardU]
      omega
    · right
      rw [hcardU]
      have hle := Finset.card_union_le Z' ZD
      omega
  · exact G.markCompKeep w q hdisj hρ hc hends h₁ h₂ hρZ hkeep
  · intro _
    exact ⟨hkeep.1, (G.markRootFacts w q hdisj hρ hc hcard hends h₁ h₂ hρZ).2.2.2.1⟩

-- proof of `markCombine3` by claude-haiku (fallback, compile round 1)
/-- `ρ` marked with its merged component `K` as a new witness. Proof:
unfold `markInv`. `insert ρ (Z' ∪ ZD) ⊆ Y' ∪ D`. Witnesses: `K` from
`markRootFacts` (subset, non-empty, connected) and `hbig`; others by
`markWUnionMem`; pairwise and card by `markWUnionPair`, `markWUnionCard`,
`markWInsert` (disjointness from `markRootFacts`). Count `markCount3`.
Components `markCompIns`. Root vacuous. -/
theorem markCombine3 {X Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (hw : ∀ P K, P ⊆ K → w P ≤ w K) (q : ℕ) (hX : G.InPi 0 X)
    (hsub : Y' ∪ D ⊆ X) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) (hρZ : ρ ∉ Z')
    (hbig : q ≤ w (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ)) :
    G.markInv w q (Y' ∪ D) ρ (insert (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) (𝒲' ∪ 𝒲D))
      (insert ρ (Z' ∪ ZD)) := by
  unfold markInv
  have h1 := h₁
  have h2 := h₂
  obtain ⟨hZ'sub, hW1, hp1, hc1, -, -⟩ := h1
  obtain ⟨hZDsub, hW2, hp2, hc2, -, -⟩ := h2
  obtain ⟨hKsub, hKmem, hKconn, hKdisj, -⟩ := G.markRootFacts w q hdisj hρ hc hcard hends h₁ h₂ hρZ
  have hKne : (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ).Nonempty := ⟨ρ, hKmem⟩
  have hcardU : (𝒲' ∪ 𝒲D).card = 𝒲'.card + 𝒲D.card :=
    markWUnionCard hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1)
      (fun W hW => (hW1 W hW).2.1)
  obtain ⟨hpIns, hcardIns⟩ := markWInsert hKne hKdisj
    (markWUnionPair hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1) hp1 hp2)
  have hcount := markCount3 (Z' := Z') (ZD := ZD) (m' := 𝒲'.card) (mD := 𝒲D.card) ρ hc1 hc2
  refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hρ,
    Finset.union_subset_union hZ'sub hZDsub⟩, ?_, hpIns, ?_, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW'
    · exact ⟨hKsub, hKne, hKconn, hbig⟩
    · exact G.markWUnionMem w q hW1 hW2 W hW'
  · rw [hcardIns, hcardU]
    exact hcount
  · exact G.markCompIns w hw q hX hsub hdisj hρ hc hcard hends h₁ h₂ hρZ
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

-- proof of `markCombine4` by claude-haiku (fallback, compile round 1)
/-- `ρ` marked as a branching vertex: its merged component is light but has
two edges to `Z' ∪ ZD`, so both `Z'` and `ZD` are non-empty (by the bound in
`markRootFacts`, `split_ifs at`, `omega`). Proof: unfold `markInv`;
witnesses as in `markCombine1`; count `markCount4` with `markWUnionCard`;
components `markCompIns`; root vacuous. -/
theorem markCombine4 {X Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (hw : ∀ P K, P ⊆ K → w P ≤ w K) (q : ℕ) (hX : G.InPi 0 X)
    (hsub : Y' ∪ D ⊆ X) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) (hρZ : ρ ∉ Z')
    (hedge : 2 ≤ (G.edgesBetween (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) (Z' ∪ ZD)).card) :
    G.markInv w q (Y' ∪ D) ρ (𝒲' ∪ 𝒲D) (insert ρ (Z' ∪ ZD)) := by
  unfold markInv
  have h1 := h₁
  have h2 := h₂
  obtain ⟨hZ'sub, hW1, hp1, hc1, -, -⟩ := h1
  obtain ⟨hZDsub, hW2, hp2, hc2, -, -⟩ := h2
  obtain ⟨-, -, -, -, hle⟩ := G.markRootFacts w q hdisj hρ hc hcard hends h₁ h₂ hρZ
  have hZ'ne : Z' ≠ ∅ := by
    intro h
    rw [if_pos h] at hle
    split_ifs at hle <;> omega
  have hZDne : ZD ≠ ∅ := by
    intro h
    rw [if_pos h] at hle
    split_ifs at hle <;> omega
  have hcardU : (𝒲' ∪ 𝒲D).card = 𝒲'.card + 𝒲D.card :=
    markWUnionCard hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1)
      (fun W hW => (hW1 W hW).2.1)
  refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hρ,
    Finset.union_subset_union hZ'sub hZDsub⟩, G.markWUnionMem w q hW1 hW2,
    markWUnionPair hdisj (fun W hW => (hW1 W hW).1) (fun W hW => (hW2 W hW).1) hp1 hp2, ?_, ?_, ?_⟩
  · rw [hcardU]
    exact markCount4 ρ hZ'ne hZDne hc1 hc2
  · exact G.markCompIns w hw q hX hsub hdisj hρ hc hcard hends h₁ h₂ hρZ
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

/-- Combination step. -/
theorem markCombine {X Y' D Z' ZD : Finset V} {𝒲' 𝒲D : Finset (Finset V)} {ρ c : V}
    (w : Finset V → ℕ) (hw : ∀ P K, P ⊆ K → w P ≤ w K) (q : ℕ) (hX : G.InPi 0 X)
    (hsub : Y' ∪ D ⊆ X) (hdisj : Disjoint Y' D) (hρ : ρ ∈ Y') (hc : c ∈ D)
    (hcard : (G.edgesBetween Y' D).card ≤ 1)
    (hends : ∀ e ∈ G.edgesBetween Y' D, G.ends e = s(ρ, c))
    (h₁ : G.markInv w q Y' ρ 𝒲' Z') (h₂ : G.markInv w q D c 𝒲D ZD) :
    ∃ (𝒲 : Finset (Finset V)) (Z : Finset V), G.markInv w q (Y' ∪ D) ρ 𝒲 Z := by
  by_cases hρZ : ρ ∈ Z'
  · exact ⟨_, _, G.markCombine1 w q hdisj hρ hc hcard hends h₁ h₂ hρZ⟩
  by_cases hkeep : (G.edgesBetween (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) (Z' ∪ ZD)).card ≤ 1 ∧
      w (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) + 1 ≤ q
  · exact ⟨_, _, G.markCombine2 w q hdisj hρ hc hcard hends h₁ h₂ hρZ hkeep⟩
  by_cases hbig : q ≤ w (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ)
  · exact ⟨_, _, G.markCombine3 w hw q hX hsub hdisj hρ hc hcard hends h₁ h₂ hρZ hbig⟩
  have hedge : 2 ≤ (G.edgesBetween (G.compVerts ((Y' ∪ D) \ (Z' ∪ ZD)) ρ) (Z' ∪ ZD)).card := by
    by_contra hlt
    exact hkeep ⟨by omega, by omega⟩
  exact ⟨_, _, G.markCombine4 w hw q hX hsub hdisj hρ hc hcard hends h₁ h₂ hρZ hedge⟩

/-! ## The forest lemma -/

/-- The rooted recursion, by strong induction on `|Y|`. -/
theorem markRec {X : Finset V} (w : Finset V → ℕ) (hw : ∀ P K, P ⊆ K → w P ≤ w K) (q : ℕ)
    (hX : G.InPi 0 X) : ∀ n, ∀ Y : Finset V, Y.card = n → Y ⊆ X → ∀ ρ ∈ Y,
      ∃ (𝒲 : Finset (Finset V)) (Z : Finset V), G.markInv w q Y ρ 𝒲 Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hYn hYX ρ hρ
  by_cases hY : Y = {ρ}
  · subst hY
    by_cases hq : q ≤ w {ρ}
    · exact ⟨_, _, G.markBaseBig w q ρ hq⟩
    · exact ⟨_, _, G.markBaseSmall w q ρ (by omega)⟩
  obtain ⟨D, c, hDY, hcD, hρD, hcard, hends⟩ := G.markSplit hX hYX hρ hY
  have hρY' : ρ ∈ Y \ D := mem_sdiff.mpr ⟨hρ, hρD⟩
  have hlt1 : (Y \ D).card < n := by
    rw [← hYn]
    exact card_lt_card ((ssubset_iff_of_subset sdiff_subset).mpr
      ⟨c, hDY hcD, fun h => (mem_sdiff.mp h).2 hcD⟩)
  have hlt2 : D.card < n := by
    rw [← hYn]
    exact card_lt_card ((ssubset_iff_of_subset hDY).mpr ⟨ρ, hρ, hρD⟩)
  obtain ⟨𝒲', Z', h₁⟩ := ih _ hlt1 (Y \ D) rfl (sdiff_subset.trans hYX) ρ hρY'
  obtain ⟨𝒲D, ZD, h₂⟩ := ih _ hlt2 D rfl (hDY.trans hYX) c hcD
  have hYeq : (Y \ D) ∪ D = Y := sdiff_union_of_subset hDY
  have key := G.markCombine w hw q hX (by rw [hYeq]; exact hYX) sdiff_disjoint hρY' hcD
    hcard hends h₁ h₂
  rw [hYeq] at key
  exact key

/-- Forest lemma. -/
theorem markForest {X : Finset V} (w : Finset V → ℕ) (hw : ∀ P K, P ⊆ K → w P ≤ w K) (q : ℕ)
    (hX : G.InPi 0 X) :
    ∃ (𝒲 : Finset (Finset V)) (Z : Finset V), Z ⊆ X ∧
      (∀ W ∈ 𝒲, W ⊆ X ∧ W.Nonempty ∧
        (∀ u ∈ W, ∀ u' ∈ W, (G.adjGraph W).Reachable u u') ∧ q ≤ w W) ∧
      (∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, W ≠ W' → Disjoint W W') ∧ Z.card ≤ 2 * 𝒲.card ∧
      ∀ v ∈ X \ Z, w (G.compVerts (X \ Z) v) + 1 ≤ q ∧
        (G.edgesBetween (G.compVerts (X \ Z) v) Z).card ≤ 2 := by
  rcases X.eq_empty_or_nonempty with hXe | ⟨ρ, hρ⟩
  · subst hXe
    exact ⟨∅, ∅, empty_subset _, by simp, by simp, by simp, by simp⟩
  obtain ⟨𝒲, Z, hZ, hW, hp, hcnt, hcomp, -⟩ := G.markRec w hw q hX _ X rfl subset_rfl ρ hρ
  refine ⟨𝒲, Z, hZ, hW, hp, ?_, hcomp⟩
  rcases hcnt with h | h
  · simp [h]
  · omega

/-! ## Spanning forest -/

/-- Invariant of the growth of a spanning forest: `S` lies inside `Y`, is a
forest on `Y`, every vertex of `Y` is joined in `S` to a root of `R`, and
distinct roots are in different components of `G[X]`. -/
def markGrowInv (X : Finset V) (a : V) (Y : Finset V) (S : Finset E) (R : Finset V) : Prop :=
  S ⊆ G.edgesIn Y ∧ (G.markSub S a).InPi 0 Y ∧ R ⊆ Y ∧
  (∀ y ∈ Y, ∃ ρ ∈ R, ((G.markSub S a).adjGraph Y).Reachable ρ y) ∧
  (∀ ρ ∈ R, ∀ ρ' ∈ R, (G.adjGraph X).Reachable ρ ρ' → ρ = ρ')

-- proof of `markGrowEmpty` by claude-haiku (fallback, compile round 1)
/-- Start of the growth. Proof: unfold; `inPi_zero_empty`; everything else
is vacuous (`simp`). -/
theorem markGrowEmpty (X : Finset V) (a : V) : G.markGrowInv X a ∅ ∅ ∅ := by
  unfold markGrowInv
  refine ⟨Finset.empty_subset _, ?_, Finset.empty_subset _, ?_, ?_⟩
  · intro v hv
    simp at hv
  · intro y hy
    simp at hy
  · intro ρ hρ
    simp at hρ

-- proof of `markGrowPendantInPi` by claude-haiku (fallback, compile round 2)
open Classical in
/-- The pendant step keeps a forest. Proof: first
`(G.markSub (insert e S) a).InPi 0 Y` from `hI` by `markAgreeInPi`: for
`f ≠ e` the ends agree (`markSubEnds`, `mem_insert`); for `f = e`, either
`e ∈ S` (ends agree) or the ends are `s(a, a)` (`a ∉ Y` as `Y ⊆ X`) and
`G.ends e = s(v, y)` (`v ∉ Y`). Then `inPi_zero_insert_pendant` with
vertex `v`: an edge `f` of `markSub (insert e S)` inside `insert v Y`
containing `v` is `e` (if `f ∈ S`, all its ends are in `Y` by `hS` but `v` is
one of them; if `f ∉ insert e S`, its ends are `s(a, a)` so `v = a ∈ X`... a
contradiction with `ha`), and `s(v, y)` is not diagonal (`v ≠ y`). -/
theorem markGrowPendantInPi {X Y : Finset V} {S : Finset E} {a v y : V} {e : E}
    (ha : a ∉ X) (hY : Y ⊆ X) (hv : v ∈ X) (hvY : v ∉ Y) (hy : y ∈ Y)
    (he : G.ends e = s(v, y)) (hS : S ⊆ G.edgesIn Y) (hI : (G.markSub S a).InPi 0 Y) :
    (G.markSub (insert e S) a).InPi 0 (insert v Y) := by
  have hagree : ∀ f, (G.markSub S a).ends f = (G.markSub (insert e S) a).ends f ∨
      ((∃ u ∈ (G.markSub S a).ends f, u ∉ Y) ∧
        ∃ u ∈ (G.markSub (insert e S) a).ends f, u ∉ Y) := by
    intro f
    by_cases hf : f ∈ S
    · exact Or.inl (by simp [markSubEnds, hf])
    · by_cases hfe : f = e
      · have hfe' : f ∈ insert e S := Finset.mem_insert.mpr (Or.inl hfe)
        refine Or.inr ⟨⟨a, ?_, fun h => ha (hY h)⟩, ⟨v, ?_, hvY⟩⟩
        · rw [markSubEnds, if_neg hf]
          exact Sym2.mem_mk_left a a
        · rw [markSubEnds, if_pos hfe', hfe, he]
          exact Sym2.mem_mk_left v y
      · exact Or.inl (by simp [markSubEnds, hf, hfe])
  have hH : (G.markSub (insert e S) a).InPi 0 Y :=
    markAgreeInPi (G.markSub S a) (G.markSub (insert e S) a) Y 0 hagree hI
  have key : ∀ f, f ∈ (G.markSub (insert e S) a).edgesIn (insert v Y) →
      v ∈ (G.markSub (insert e S) a).ends f → f = e := by
    intro f hf hvf
    have hsub : ∀ u ∈ (G.markSub (insert e S) a).ends f, u ∈ insert v Y :=
      (Finset.mem_filter.mp hf).2
    have hfin : f ∈ insert e S := by
      by_contra hn
      rw [markSubEnds, if_neg hn, Sym2.mem_iff] at hvf
      have hva : v = a := by
        rcases hvf with h | h <;> exact h
      exact ha (hva ▸ hv)
    by_cases hfS : f ∈ S
    · exfalso
      have hfY : f ∈ G.edgesIn Y := hS hfS
      rw [markSubEnds, if_pos hfin] at hvf
      exact hvY ((Finset.mem_filter.mp hfY).2 v hvf)
    · rcases Finset.mem_insert.mp hfin with h | h
      · exact h
      · exact absurd h hfS
  refine inPi_zero_insert_pendant (G.markSub (insert e S) a) hH hvY ?_
  intro f hf f' hf' hvf hvf'
  have h1 := key f hf hvf
  have h2 := key f' hf' hvf'
  refine ⟨h1.trans h2.symm, ?_⟩
  rw [h1, markSubEnds, if_pos (Finset.mem_insert_self e S), he, Sym2.mk_isDiag_iff]
  intro hd
  exact hvY (by rw [hd]; exact hy)

-- proof of `markGrowPendant` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Pendant step. Proof: unfold `markGrowInv`. `insert e S ⊆
G.edgesIn (insert v Y)` (`markEdgesInMono`, and the ends of `e` are `v, y`);
forest by `markGrowPendantInPi`; `R ⊆ insert v Y`; reachability: for old
vertices lift with `markSubMono`; for `v` take the root of `y`, lift, and
append the adjacency `y ~ v` (`markSubAdjOf` with `e ∈ insert e S`, swap
`s(v, y)`). Roots unchanged. -/
theorem markGrowPendant {X Y R : Finset V} {S : Finset E} {a v y : V} {e : E}
    (ha : a ∉ X) (hY : Y ⊆ X) (hv : v ∈ X) (hvY : v ∉ Y) (hy : y ∈ Y)
    (he : G.ends e = s(v, y)) (h : G.markGrowInv X a Y S R) :
    G.markGrowInv X a (insert v Y) (insert e S) R := by
  unfold markGrowInv at h ⊢
  obtain ⟨hS, hI, hR, hreach, hroot⟩ := h
  have hsubE : insert e S ⊆ G.edgesIn (insert v Y) := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hfS
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
      rw [he, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hy
    · exact G.markEdgesInMono (Finset.subset_insert v Y) (hS hfS)
  refine ⟨hsubE, G.markGrowPendantInPi ha hY hv hvY hy he hS hI, ?_, ?_, hroot⟩
  · intro r hr
    exact Finset.mem_insert_of_mem (hR hr)
  · intro y' hy'
    rcases Finset.mem_insert.mp hy' with hyv | hyY
    · obtain ⟨ρ, hρR, hreachρ⟩ := hreach y hy
      have hne : y ≠ v := by
        rintro rfl
        exact hvY hy
      have hends' : G.ends e = s(y, v) := he.trans Sym2.eq_swap
      have hadj : ((G.markSub (insert e S) a).adjGraph (insert v Y)).Adj y v :=
        G.markSubAdjOf (Finset.mem_insert_self e S) (Finset.mem_insert_of_mem hy)
          (Finset.mem_insert_self v Y) hne hends'
      refine ⟨ρ, hρR, ?_⟩
      rw [hyv]
      exact (G.markSubMono (Finset.subset_insert e S) (Finset.subset_insert v Y) hreachρ).trans
        (SimpleGraph.Adj.reachable hadj)
    · obtain ⟨ρ, hρR, hreachρ⟩ := hreach y' hyY
      exact ⟨ρ, hρR, G.markSubMono (Finset.subset_insert e S) (Finset.subset_insert v Y) hreachρ⟩

-- proof of `markGrowRootInPi` by claude-haiku (fallback, compile round 1)
/-- The isolated step keeps a forest. Proof: `inPi_zero_insert_pendant`
for `markSub S a` and vertex `v`; its degree hypothesis is vacuous: an edge
inside `insert v Y` containing `v` is either in `S` (then inside `Y` by `hS`,
but `v ∉ Y`) or has ends `s(a, a)` (then `v = a`, but `v ∈ X`, `a ∉ X`). -/
theorem markGrowRootInPi {X Y : Finset V} {S : Finset E} {a v : V}
    (ha : a ∉ X) (hv : v ∈ X) (hvY : v ∉ Y) (hS : S ⊆ G.edgesIn Y)
    (hI : (G.markSub S a).InPi 0 Y) : (G.markSub S a).InPi 0 (insert v Y) := by
  have key : ∀ f, v ∈ (G.markSub S a).ends f → False := by
    intro f hvf
    by_cases hfS : f ∈ S
    · rw [markSubEnds, if_pos hfS] at hvf
      exact hvY ((Finset.mem_filter.mp (hS hfS)).2 v hvf)
    · rw [markSubEnds, if_neg hfS, Sym2.mem_iff] at hvf
      rcases hvf with h | h
      · exact ha (by rw [← h]; exact hv)
      · exact ha (by rw [← h]; exact hv)
  refine inPi_zero_insert_pendant (G.markSub S a) hI hvY ?_
  intro f _ f' _ hvf _
  exact (key f hvf).elim

-- proof of `markGrowRoot` by claude-haiku (fallback, compile round 1)
/-- New root step. Proof: unfold; `S ⊆ G.edgesIn (insert v Y)`
(`markEdgesInMono`); `markGrowRootInPi`; `insert v R ⊆ insert v Y`; `v`
reaches itself, old vertices via `markSubMono`; roots: a new pair involves
`v` and an old root `ρ ∈ Y`, and `hnr` (with `Reachable.symm`) excludes it. -/
theorem markGrowRoot {X Y R : Finset V} {S : Finset E} {a v : V}
    (ha : a ∉ X) (hY : Y ⊆ X) (hv : v ∈ X) (hvY : v ∉ Y)
    (hnr : ∀ y ∈ Y, ¬ (G.adjGraph X).Reachable y v) (h : G.markGrowInv X a Y S R) :
    G.markGrowInv X a (insert v Y) S (insert v R) := by
  unfold markGrowInv at h ⊢
  obtain ⟨hS, hI, hR, hreach, hroots⟩ := h
  refine ⟨fun f hf => G.markEdgesInMono (Finset.subset_insert v Y) (hS hf),
    G.markGrowRootInPi ha hv hvY hS hI, Finset.insert_subset_insert v hR, ?_, ?_⟩
  · intro y' hy'
    rcases Finset.mem_insert.mp hy' with hyv | hyY
    · rw [hyv]
      exact ⟨v, Finset.mem_insert_self v R, SimpleGraph.Reachable.refl v⟩
    · obtain ⟨ρ, hρR, hr⟩ := hreach y' hyY
      exact ⟨ρ, Finset.mem_insert_of_mem hρR,
        G.markSubMono (Finset.Subset.refl S) (Finset.subset_insert v Y) hr⟩
  · intro ρ hρ ρ' hρ' hr
    rcases Finset.mem_insert.mp hρ with hρv | hρR
    · rcases Finset.mem_insert.mp hρ' with hρ'v | hρ'R
      · rw [hρv, hρ'v]
      · rw [hρv] at hr
        exact absurd hr.symm (hnr ρ' (hR hρ'R))
    · rcases Finset.mem_insert.mp hρ' with hρ'v | hρ'R
      · rw [hρ'v] at hr
        exact absurd hr (hnr ρ (hR hρR))
      · exact hroots ρ hρR ρ' hρ'R hr

-- proof of `markGrowChoice` by claude-haiku (fallback, compile round 1)
/-- Choice of the next vertex. Proof: `by_cases` the left disjunct. If it
fails, take `v ∈ X \ Y` (`exists_of_ssubset` / card). If `Reachable y v` in
`G[X]` with `y ∈ Y`, `inPi_zero_mono_cross (G.adjGraph X) Y y v` gives `x ∈ Y`,
`z ∉ Y`, `Adj x z` (so `z ∈ X` and an edge `s(x, z)`, swapped to `s(z, x)`),
which is the left disjunct, contradiction. -/
theorem markGrowChoice {X Y : Finset V} (hY : Y ⊆ X) (hlt : Y.card < X.card) :
    (∃ v ∈ X, v ∉ Y ∧ ∃ y ∈ Y, ∃ e, G.ends e = s(v, y)) ∨
      (∃ v ∈ X, v ∉ Y ∧ ∀ y ∈ Y, ¬ (G.adjGraph X).Reachable y v) := by
  by_cases hc : ∃ v ∈ X, v ∉ Y ∧ ∃ y ∈ Y, ∃ e, G.ends e = s(v, y)
  · exact Or.inl hc
  · right
    have hex : ∃ v ∈ X, v ∉ Y := by
      by_contra hne
      have hsub : X ⊆ Y := fun x hx => by
        by_contra hxY
        exact hne ⟨x, hx, hxY⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨v, hvX, hvY⟩ := hex
    refine ⟨v, hvX, hvY, fun y hy hr => ?_⟩
    obtain ⟨x, z, hxY, hzY, hadj⟩ := inPi_zero_mono_cross (G.adjGraph X) Y y v hy hvY hr
    obtain ⟨hxX, hzX, -, e, he⟩ := (G.markAdjIff).mp hadj
    exact hc ⟨z, hzX, hzY, x, hxY, e, he.trans Sym2.eq_swap⟩

/-- Growth, by induction on `n`. -/
theorem markGrow {X : Finset V} {a : V} (ha : a ∉ X) :
    ∀ n ≤ X.card, ∃ Y ⊆ X, Y.card = n ∧ ∃ (S : Finset E) (R : Finset V),
      G.markGrowInv X a Y S R := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, empty_subset _, card_empty, ∅, ∅, G.markGrowEmpty X a⟩
  | succ n ih =>
    intro hn
    obtain ⟨Y, hY, hYn, S, R, hI⟩ := ih (by omega)
    rcases G.markGrowChoice hY (by omega) with ⟨v, hv, hvY, y, hy, e, he⟩ | ⟨v, hv, hvY, hnr⟩
    · exact ⟨insert v Y, insert_subset hv hY, by rw [card_insert_of_notMem hvY, hYn],
        _, _, G.markGrowPendant ha hY hv hvY hy he hI⟩
    · exact ⟨insert v Y, insert_subset hv hY, by rw [card_insert_of_notMem hvY, hYn],
        _, _, G.markGrowRoot ha hY hv hvY hnr hI⟩

/-- A spanning forest exists. -/
theorem markSpanning {X : Finset V} {a : V} (ha : a ∉ X) :
    ∃ S : Finset E, (G.markSub S a).InPi 0 X ∧
      ∀ u ∈ X, ∀ v ∈ X, (G.adjGraph X).Reachable u v →
        ((G.markSub S a).adjGraph X).Reachable u v := by
  obtain ⟨Y, hY, hYn, S, R, hS, hI, -, hreach, hroots⟩ := G.markGrow ha X.card le_rfl
  have hYX : Y = X := eq_of_subset_of_card_le hY (by omega)
  subst hYX
  refine ⟨S, hI, fun u hu v hv huv => ?_⟩
  obtain ⟨ρ, hρ, hρu⟩ := hreach u hu
  obtain ⟨ρ', hρ', hρv⟩ := hreach v hv
  have heq : ρ = ρ' := hroots ρ hρ ρ' hρ'
    (((G.markSubReach hρu).trans huv).trans (G.markSubReach hρv).symm)
  subst heq
  exact hρu.symm.trans hρv

/-! ## Lifting from the forest to `F` -/

-- proof of `markPhiClosed` by claude-haiku (fallback, compile round 1)
/-- Splitting a union of forest components off one component. Proof:
`K := G.compVerts B v ⊆ P` by `hcl`; `P \ K ⊆ B`; for `u ∈ P \ K`,
`G.compVerts B u ⊆ P` and is disjoint from `K` (a common `x` gives
`G.compVerts B u = G.compVerts B x = G.compVerts B v` by `markCompEqOfMem`,
so `u ∈ K` via `markSelfMem`). -/
theorem markPhiClosed {B P : Finset V} (hP : P ⊆ B) (hcl : ∀ u ∈ P, G.compVerts B u ⊆ P)
    {v : V} (hv : v ∈ P) :
    G.compVerts B v ⊆ P ∧ P \ G.compVerts B v ⊆ B ∧
      ∀ u ∈ P \ G.compVerts B v, G.compVerts B u ⊆ P \ G.compVerts B v := by
  refine ⟨hcl v hv, fun x hx => hP (Finset.mem_sdiff.mp hx).1, ?_⟩
  intro u hu
  have huP : u ∈ P := (Finset.mem_sdiff.mp hu).1
  have huK : u ∉ G.compVerts B v := (Finset.mem_sdiff.mp hu).2
  intro w hw
  refine Finset.mem_sdiff.mpr ⟨hcl u huP hw, ?_⟩
  intro hwK
  apply huK
  have h1 : G.compVerts B w = G.compVerts B u := G.markCompEqOfMem hw
  have h2 : G.compVerts B w = G.compVerts B v := G.markCompEqOfMem hwK
  have h3 : u ∈ G.compVerts B u := G.markSelfMem (hP huP)
  have h4 : G.compVerts B u = G.compVerts B v := h1.symm.trans h2
  rw [← h4]
  exact h3

-- proof of `markPhiEdges` by claude-haiku (fallback, compile round 1)
/-- Edges of `P` split along the component `K` of `v`. Proof:
`markEdgesInSplit`; an adjacency of `G[P]` from `x ∈ K` to `y ∈ P \ K` is an
adjacency of `G[B]` (`markAdjMono hP`), so `y ∈ K` by `markCompClosed`. -/
theorem markPhiEdges {B P : Finset V} (hP : P ⊆ B) (hcl : ∀ u ∈ P, G.compVerts B u ⊆ P)
    {v : V} (hv : v ∈ P) :
    (G.edgesIn P).card = (G.edgesIn (G.compVerts B v)).card +
      (G.edgesIn (P \ G.compVerts B v)).card := by
  have hKP := (G.markPhiClosed hP hcl hv).1
  have hno : ∀ x ∈ G.compVerts B v, ∀ y ∈ P \ G.compVerts B v,
      ¬ (G.adjGraph P).Adj x y := by
    intro x hx y hy hadj
    have hBadj : (G.adjGraph B).Adj x y := G.markAdjMono hP hadj
    exact (Finset.mem_sdiff.mp hy).2 (G.markCompClosed hx hBadj)
  exact G.markEdgesInSplit hKP hno

-- proof of `markPhi` by claude-haiku (fallback, compile round 2)
/-- Unions of light tree components with at most two edges to `Z`. Proof:
strong induction on `n` (`Nat.strong_induction_on`). If `P = ∅`: `hw0`,
`markEdgesBetweenEmptyLeft`, `simp`. Else pick `v ∈ P`, `K = G.compVerts B v`;
`markPhiClosed` gives `K ⊆ P` and the closedness of `P \ K`, and
`(P \ K).card < n` (`card_sdiff`, `v ∈ K` by `markSelfMem`). Apply the
induction hypothesis to `P \ K`. Split: `P = K ∪ (P \ K)`
(`union_sdiff_of_subset`), so `w P = w K + w (P \ K)` (`hadd`),
`|E(P, Z)| = |E(K, Z)| + |E(P \ K, Z)|` (`markEdgesBetweenUnionLeftEq`, with
`hBZ`), `|E(P)| = |E(K)| + |E(P \ K)|` (`markPhiEdges`), `|P| = |K| + |P \ K|`.
For `K`: `hcomp v`, `markCompTreeBound`, and `markPhiArith`. Add up (`add_mul`,
`omega`/`nlinarith`). -/
theorem markPhi {B Z : Finset V} (hB : G.InPi 0 B) (hBZ : Disjoint B Z) (w : Finset V → ℕ)
    (q : ℕ) (hw0 : w ∅ = 0) (hadd : ∀ P Q, Disjoint P Q → P ∪ Q ⊆ B → w (P ∪ Q) = w P + w Q)
    (hcomp : ∀ u ∈ B, w (G.compVerts B u) + 1 ≤ q ∧
      (G.edgesBetween (G.compVerts B u) Z).card ≤ 2) :
    ∀ n, ∀ P : Finset V, P.card = n → P ⊆ B → (∀ u ∈ P, G.compVerts B u ⊆ P) →
      w P + (G.edgesIn P).card * (q - 1) ≤ P.card * (q - 1) ∧
      (G.edgesBetween P Z).card + 2 * (G.edgesIn P).card ≤ 2 * P.card := by
  have hne : ∀ z : Sym2 V, ∃ u, u ∈ z :=
    fun z => Sym2.ind (f := fun z => ∃ u, u ∈ z) (fun x y => ⟨x, Sym2.mem_mk_left x y⟩) z
  have hE0 : (G.edgesIn (∅ : Finset V)).card = 0 := by
    rw [Finset.card_eq_zero]
    ext e
    constructor
    · intro he
      obtain ⟨u, hu⟩ := hne (G.ends e)
      have := (inPi_zero_mono_mem_edgesIn G).mp he u hu
      simp at this
    · intro h
      simp at h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hPn hPB hPcl
    rcases P.eq_empty_or_nonempty with hPe | ⟨v, hv⟩
    · subst hPe
      simp [hw0, hE0, G.markEdgesBetweenEmptyLeft Z]
    · have hvB : v ∈ B := hPB hv
      have hKP := (G.markPhiClosed hPB hPcl hv).1
      have hQB := (G.markPhiClosed hPB hPcl hv).2.1
      have hQcl := (G.markPhiClosed hPB hPcl hv).2.2
      have hcardKQ := Finset.card_sdiff_add_card_eq_card hKP
      have hKpos : 0 < (G.compVerts B v).card := Finset.card_pos.mpr ⟨v, G.markSelfMem hvB⟩
      have hlt : (P \ G.compVerts B v).card < n := by omega
      obtain ⟨ihw, ihb⟩ := ih _ hlt (P \ G.compVerts B v) rfl hQB hQcl
      obtain ⟨hcv, hbK⟩ := hcomp v hvB
      have hTree := G.markCompTreeBound hB hvB
      have hA := markPhiArith _ _ _ q hcv hTree
      have hKQB : G.compVerts B v ∪ (P \ G.compVerts B v) ⊆ B := by
        rw [Finset.union_sdiff_of_subset hKP]
        exact hPB
      have hsplitW : w P = w (G.compVerts B v) + w (P \ G.compVerts B v) := by
        have h := hadd (G.compVerts B v) (P \ G.compVerts B v) Finset.disjoint_sdiff hKQB
        rw [Finset.union_sdiff_of_subset hKP] at h
        exact h
      have hsplitE := G.markPhiEdges hPB hPcl hv
      have hsplitB : (G.edgesBetween P Z).card = (G.edgesBetween (G.compVerts B v) Z).card +
          (G.edgesBetween (P \ G.compVerts B v) Z).card := by
        have h := G.markEdgesBetweenUnionLeftEq (Finset.disjoint_sdiff
          (s := G.compVerts B v) (t := P)) (Disjoint.mono_left hKQB hBZ)
        rw [Finset.union_sdiff_of_subset hKP] at h
        exact h
      constructor
      · rw [hsplitW, hsplitE, ← hcardKQ]
        nlinarith [hA, ihw, add_mul (G.edgesIn (G.compVerts B v)).card
          (G.edgesIn (P \ G.compVerts B v)).card (q - 1),
          add_mul (P \ G.compVerts B v).card (G.compVerts B v).card (q - 1)]
      · rw [hsplitB, hsplitE, ← hcardKQ]
        omega

-- proof of `markTUnion` by claude-haiku (fallback, compile round 1)
/-- A component of `G[B]` is a union of components of the forest
`markSub G S a` on `B`. Proof: `w ∈ (markSub).compVerts B u` gives a
`markSub`-reachability `u → w`, hence a `G`-reachability (`markSubReach`);
with `u ∈ G.compVerts B v` (reachability `v → u`) get `v → w`. -/
theorem markTUnion {B : Finset V} {S : Finset E} {a v : V} :
    ∀ u ∈ G.compVerts B v, (G.markSub S a).compVerts B u ⊆ G.compVerts B v := by
  intro u hu w hw
  obtain ⟨hwB, hr⟩ := (inPi_zero_mono_mem_compVerts (G.markSub S a)).mp hw
  obtain ⟨-, hvu⟩ := (inPi_zero_mono_mem_compVerts G).mp hu
  exact (inPi_zero_mono_mem_compVerts G).mpr ⟨hwB, hvu.trans (G.markSubReach hr)⟩

-- proof of `markSpanComp` by claude-haiku (fallback, compile round 1)
/-- With a spanning forest, components of `G[X]` and of the forest agree.
Proof: `ext w`; membership lemma; `markSubReach` for one direction, `hspan`
(with `v, w ∈ X`) for the other. -/
theorem markSpanComp {X : Finset V} {S : Finset E} {a : V}
    (hspan : ∀ u ∈ X, ∀ v ∈ X, (G.adjGraph X).Reachable u v →
      ((G.markSub S a).adjGraph X).Reachable u v) (v : V) :
    (G.markSub S a).compVerts X v = G.compVerts X v := by
  by_cases hvX : v ∈ X
  · ext w
    rw [inPi_zero_mono_mem_compVerts (G.markSub S a), inPi_zero_mono_mem_compVerts G]
    constructor
    · rintro ⟨hw, hr⟩
      exact ⟨hw, G.markSubReach hr⟩
    · rintro ⟨hw, hr⟩
      exact ⟨hw, hspan v hvX w hw hr⟩
  · rw [G.markCompNotMem hvX, (G.markSub S a).markCompNotMem hvX]

-- proof of `markExtraSub` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Edges inside `T` and from `T` to `Z` are edges of the component `C ⊇ T`
of `G[X]`. Proof: an edge inside `T` is inside `C`. An edge `s(x, y)` with
`x ∈ T`, `y ∈ Z ⊆ X` has `x ≠ y` (`hTZ`), so `(G.adjGraph X).Adj x y`
(`x ∈ X` as `C ⊆ X`) and `y ∈ C` by `markCompClosed`. -/
theorem markExtraSub {X Z T : Finset V} {v : V} (hZ : Z ⊆ X) (hTZ : Disjoint T Z)
    (hT : T ⊆ G.compVerts X v) :
    G.edgesIn T ∪ G.edgesBetween T Z ⊆ G.edgesIn (G.compVerts X v) := by
  intro e he
  rcases Finset.mem_union.mp he with h1 | h2
  · exact (inPi_zero_mono_mem_edgesIn G).mpr
      (fun u hu => hT ((inPi_zero_mono_mem_edgesIn G).mp h1 u hu))
  · obtain ⟨x, hxT, y, hyZ, hends⟩ := (G.markMemEdgesBetween).mp h2
    have hxC : x ∈ G.compVerts X v := hT hxT
    have hxX : x ∈ X := G.markCompSub X v hxC
    have hyX : y ∈ X := hZ hyZ
    have hne : x ≠ y := by
      intro h
      apply Finset.disjoint_left.mp hTZ hxT
      rw [h]
      exact hyZ
    have hadj : (G.adjGraph X).Adj x y := (G.markAdjIff).mpr ⟨hxX, hyX, hne, e, hends⟩
    have hyC : y ∈ G.compVerts X v := G.markCompClosed hxC hadj
    apply (inPi_zero_mono_mem_edgesIn G).mpr
    intro u hu
    rw [hends] at hu
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact hxC
    · exact hyC

-- proof of `markLiftExtra` by claude-haiku (fallback, compile round 1)
/-- Non-forest edges of `T` and between `T` and `Z` are non-forest edges of
`C`. Proof: `classical`. With `C = G.compVerts X v`, rewrite the three
`markSub` sets as `filter (· ∈ S)` (`markSubEdgesIn`, `markSubEdgesBetween`;
`a ∉ T`, `a ∉ C` since they lie in `X`). For `F = G.edgesIn T ∪ G.edgesBetween T Z`
(disjoint, `markEdgesBetweenDisjEdgesIn`) use
`filter_card_add_filter_neg_card_eq_card` on `F` and on `G.edgesIn C`, and
`card_le_card` of `filter_subset_filter` for `F ⊆ G.edgesIn C`
(`markExtraSub`) applied to the predicate `· ∉ S`; `filter_union`,
`card_union_of_disjoint`; `omega`. -/
theorem markLiftExtra {X Z T : Finset V} {S : Finset E} {a : V} (ha : a ∉ X) (hZ : Z ⊆ X)
    (hTZ : Disjoint T Z) {v : V} (hT : T ⊆ G.compVerts X v) :
    (G.edgesIn T).card + (G.edgesBetween T Z).card +
        ((G.markSub S a).edgesIn (G.compVerts X v)).card ≤
      (G.edgesIn (G.compVerts X v)).card + ((G.markSub S a).edgesIn T).card +
        ((G.markSub S a).edgesBetween T Z).card := by
  classical
  have hF := G.markExtraSub hZ hTZ hT
  have hdisj := G.markEdgesBetweenDisjEdgesIn hTZ
  have hCa : a ∉ G.compVerts X v := fun h => ha (G.markCompSub X v h)
  have hTa : a ∉ T := fun h => ha (G.markCompSub X v (hT h))
  rw [G.markSubEdgesIn hCa, G.markSubEdgesIn hTa, G.markSubEdgesBetween hTa]
  have h1 : ((G.edgesIn (G.compVerts X v)).filter (· ∈ S)).card +
      ((G.edgesIn (G.compVerts X v)).filter (· ∉ S)).card =
      (G.edgesIn (G.compVerts X v)).card := Finset.card_filter_add_card_filter_not _
  have h2 : ((G.edgesIn T).filter (· ∈ S)).card + ((G.edgesIn T).filter (· ∉ S)).card =
      (G.edgesIn T).card := Finset.card_filter_add_card_filter_not _
  have h3 : ((G.edgesBetween T Z).filter (· ∈ S)).card +
      ((G.edgesBetween T Z).filter (· ∉ S)).card = (G.edgesBetween T Z).card :=
    Finset.card_filter_add_card_filter_not _
  have hdisjN : Disjoint ((G.edgesIn T).filter (· ∉ S)) ((G.edgesBetween T Z).filter (· ∉ S)) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
  have hNsub : ((G.edgesIn T).filter (· ∉ S)) ∪ ((G.edgesBetween T Z).filter (· ∉ S)) ⊆
      (G.edgesIn (G.compVerts X v)).filter (· ∉ S) := by
    intro f hf
    rcases Finset.mem_union.mp hf with h | h
    · exact Finset.mem_filter.mpr ⟨hF (Finset.mem_union_left _ (Finset.mem_filter.mp h).1),
        (Finset.mem_filter.mp h).2⟩
    · exact Finset.mem_filter.mpr ⟨hF (Finset.mem_union_right _ (Finset.mem_filter.mp h).1),
        (Finset.mem_filter.mp h).2⟩
  have hcardN := Finset.card_le_card hNsub
  rw [Finset.card_union_of_disjoint hdisjN] at hcardN
  omega

/-- The bounds for one component `T` of `F - Z`. -/
theorem markLiftT {A Z : Finset V} {S : Finset E} {a : V} (r q : ℕ) (ha : a ∈ A)
    (hF : G.InPi r (univ \ A))
    (hH : (G.markSub S a).InPi 0 (univ \ A))
    (hspan : ∀ u ∈ univ \ A, ∀ v ∈ univ \ A, (G.adjGraph (univ \ A)).Reachable u v →
      ((G.markSub S a).adjGraph (univ \ A)).Reachable u v)
    (hZ : Z ⊆ univ \ A)
    (hcomp : ∀ v ∈ (univ \ A) \ Z,
      G.att A ((G.markSub S a).compVerts ((univ \ A) \ Z) v) + 1 ≤ q ∧
      ((G.markSub S a).edgesBetween ((G.markSub S a).compVerts ((univ \ A) \ Z) v) Z).card ≤ 2)
    {v : V} (hv : v ∈ (univ \ A) \ Z) :
    G.att A (G.compVerts ((univ \ A) \ Z) v) ≤ (r + 1) * (q - 1) ∧
      (G.edgesBetween (G.compVerts ((univ \ A) \ Z) v) Z).card ≤ 2 * r + 2 := by
  set X := univ \ A with hXdef
  set H := G.markSub S a with hHdef
  set T := G.compVerts (X \ Z) v with hTdef
  set C := G.compVerts X v with hCdef
  have haX : a ∉ X := by simp [hXdef, ha]
  have hvX : v ∈ X := (mem_sdiff.mp hv).1
  have hTsub : T ⊆ X \ Z := G.markCompSub _ _
  have hTX : T ⊆ X := hTsub.trans sdiff_subset
  have hTZ : Disjoint T Z := disjoint_of_subset_left hTsub sdiff_disjoint
  have hTC : T ⊆ C := G.markCompMono sdiff_subset v
  have hvT : v ∈ T := G.markSelfMem hv
  -- (1), (2): the forest pieces of `T`
  have hphi := H.markPhi (inPi_zero_mono H hH sdiff_subset) sdiff_disjoint (G.att A) q
    (G.markAttEmpty A)
    (fun P Q hPQ hPQB => G.markAttUnion A hPQ
      (disjoint_of_subset_left (hPQB.trans sdiff_subset) sdiff_disjoint))
    hcomp T.card T rfl hTsub (G.markTUnion)
  -- (3): `T` is connected in `G`
  have h3 : T.card ≤ (G.edgesIn T).card + 1 := G.markCardLeEdges ⟨v, hvT⟩ G.markCompConn
  -- (4): non-forest edges
  have h4 := G.markLiftExtra (S := S) haX hZ hTZ hTC
  -- (5): `C` has excess at most `r`
  have h5 : (G.edgesIn C).card + 1 ≤ C.card + r := by
    have := hF v hvX
    rwa [G.markCompEdgesEq] at this
  -- (6): `C` is connected in the forest
  have h6 : C.card ≤ (H.edgesIn C).card + 1 := by
    have hC : H.compVerts X v = C := G.markSpanComp hspan v
    rw [← hC]
    exact H.markCardLeEdges ⟨v, H.markSelfMem hvX⟩ H.markCompConn
  have h7 : (H.edgesIn T).card ≤ (G.edgesIn T).card :=
    G.markSubEdgesInLe (fun h => haX (hTX h))
  have h8 : (H.edgesBetween T Z).card ≤ (G.edgesBetween T Z).card :=
    G.markSubEdgesBetweenLe (fun h => haX (hTX h))
  exact markArith _ T.card _ _ _ _ C.card _ _ r (q - 1) hphi.1 hphi.2 h3 h4 h5 h6 h7 h8

/-! ## Assembly -/

-- proof of `markEmptyA` by claude-haiku (fallback, compile round 2)
/-- The case `A = ∅`: all weights vanish. Proof: `m = 0`, `W = Fin.elim0`
(or `fun i => i.elim0`), `Z = ∅`; every `att` is the card of
`G.edgesBetween _ ∅ = ∅` (`markEdgesBetweenEmptyRight`), and
`G.edgesBetween _ ∅` has card `0`. -/
theorem markEmptyA (r q : ℕ) (A : Finset V) (hF : G.InPi r (univ \ A)) (hA : A = ∅) :
    ∃ (m : ℕ) (W : Fin m → Finset V) (Z : Finset V),
      (∀ i, W i ⊆ univ \ A) ∧ (∀ i i', i ≠ i' → Disjoint (W i) (W i')) ∧ Z ⊆ univ \ A ∧
      (∀ i, (W i).Nonempty ∧
        (∀ u ∈ W i, ∀ v ∈ W i, (G.adjGraph (W i)).Reachable u v) ∧ q ≤ G.att A (W i)) ∧
      Z.card ≤ 2 * m ∧
      ∀ v ∈ (univ \ A) \ Z,
        G.att A (G.compVerts ((univ \ A) \ Z) v) ≤ (r + 1) * (q - 1) ∧
        (G.edgesBetween (G.compVerts ((univ \ A) \ Z) v) Z).card ≤ 2 * r + 2 := by
  subst hA
  refine ⟨0, fun i => i.elim0, ∅, fun i => i.elim0, fun i => i.elim0, Finset.empty_subset _,
    fun i => i.elim0, by simp, ?_⟩
  intro v _
  constructor
  · simp [att, G.markEdgesBetweenEmptyRight]
  · simp [G.markEdgesBetweenEmptyRight]

namespace Proved

theorem marking (r q : ℕ) (A : Finset V) (hF : G.InPi r (univ \ A)) :
    ∃ (m : ℕ) (W : Fin m → Finset V) (Z : Finset V),
      (∀ i, W i ⊆ univ \ A) ∧ (∀ i i', i ≠ i' → Disjoint (W i) (W i')) ∧ Z ⊆ univ \ A ∧
      (∀ i, (W i).Nonempty ∧
        (∀ u ∈ W i, ∀ v ∈ W i, (G.adjGraph (W i)).Reachable u v) ∧ q ≤ G.att A (W i)) ∧
      Z.card ≤ 2 * m ∧
      ∀ v ∈ (univ \ A) \ Z,
        G.att A (G.compVerts ((univ \ A) \ Z) v) ≤ (r + 1) * (q - 1) ∧
        (G.edgesBetween (G.compVerts ((univ \ A) \ Z) v) Z).card ≤ 2 * r + 2 := by
  rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
  · exact G.markEmptyA r q A hF hA
  have haX : a ∉ univ \ A := by simp [ha]
  obtain ⟨S, hH, hspan⟩ := G.markSpanning haX
  obtain ⟨𝒲, Z, hZ, hW, hp, hcard, hcomp⟩ :=
    (G.markSub S a).markForest (G.att A) (fun P K h => G.markAttMono A h) q hH
  obtain ⟨m, W, hm, hWmem, hWdisj⟩ := markConvert 𝒲 hp
  refine ⟨m, W, Z, fun i => (hW _ (hWmem i)).1, hWdisj, hZ, fun i =>
    ⟨(hW _ (hWmem i)).2.1, fun u hu u' hu' => G.markSubReach ((hW _ (hWmem i)).2.2.1 u hu u' hu'),
      (hW _ (hWmem i)).2.2.2⟩, by omega, fun v hv => G.markLiftT r q ha hF hH hspan hZ hcomp hv⟩

end Proved

end MGraph

end SubexpDeletion
