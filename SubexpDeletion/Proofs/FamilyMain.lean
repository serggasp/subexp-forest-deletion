module

public import SubexpDeletion.Proofs.FamilyHelpers

@[expose] public section

/-!
# `lem:family`: helpers and assembled proofs

The targets of `SubexpDeletion/Family.lean` are restated in
`SubexpDeletion.MGraph.Proved` and proved from the helpers below and the
general facts of `SubexpDeletion/Proofs/FamilyHelpers.lean`.

Notation used in the docstrings (written out in full in the statements):
* `Hit = (outComps U B).filter (¬ Disjoint · S)` (hit components),
  `Act = (outComps U B).filter (Active B S)` (active components),
  `Ecore = (edgesIn B).filter (no end in S)` (surviving core edges),
  `W = (B \ S) ∪ ⋃ Act`;
* `PT T = (edgesIn (T ∪ (B \ S))).filter (some end in T)`
  (edges and surviving attachment edges of `T`);
* `V' = vertsG' U B F'`;
* `Xl = (S' ∩ B).image x ∪ ⋃_{A ∈ F'} flags(A)` (the set `X` of the proof of
  (c));
* crossing edges of `Y, T`: `edgesIn (Y ∪ T) \ (edgesIn Y ∪ edgesIn T)`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : MGraph V E)

/-! ### Outside components -/

/-- Membership in `outComps`. Proof: `simp [outComps]` (`mem_image`). -/
theorem famMem_outComps {U B T : Finset V} :
    T ∈ G.outComps U B ↔ ∃ v ∈ U \ B, G.compVerts (U \ B) v = T := by
  simp [outComps]

/-- The component of `v ∈ U \ B` is an outside component. -/
theorem famOutComps_of_mem {U B : Finset V} {v : V} (hv : v ∈ U \ B) :
    G.compVerts (U \ B) v ∈ G.outComps U B :=
  G.famMem_outComps.mpr ⟨v, hv, rfl⟩

/-- An outside component lies in `U \ B`. Proof: `famMem_outComps` and
`famCompVerts_sub`. -/
theorem famOutComps_sub {U B T : Finset V} (hT : T ∈ G.outComps U B) : T ⊆ U \ B := by
  obtain ⟨v, -, rfl⟩ := G.famMem_outComps.mp hT
  exact G.famCompVerts_sub _ v

/-- An outside component is the component of each of its vertices.
Proof: `famMem_outComps` and `famCompVerts_eq_of_mem`. -/
theorem famOutComps_eq {U B T : Finset V} (hT : T ∈ G.outComps U B) {v : V} (hv : v ∈ T) :
    G.compVerts (U \ B) v = T := by
  obtain ⟨w, -, rfl⟩ := G.famMem_outComps.mp hT
  exact G.famCompVerts_eq_of_mem hv

/-- An outside component is nonempty. Proof: `famCompVerts_self`. -/
theorem famOutComps_nonempty {U B T : Finset V} (hT : T ∈ G.outComps U B) : T.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := G.famMem_outComps.mp hT
  exact ⟨v, G.famCompVerts_self hv⟩

/-- Distinct outside components are disjoint. Proof: `famMem_outComps` and
`famCompVerts_disj`. -/
theorem famOutComps_disj {U B T T' : Finset V} (hT : T ∈ G.outComps U B)
    (hT' : T' ∈ G.outComps U B) (hne : T ≠ T') : Disjoint T T' := by
  obtain ⟨v, -, rfl⟩ := G.famMem_outComps.mp hT
  obtain ⟨w, -, rfl⟩ := G.famMem_outComps.mp hT'
  exact G.famCompVerts_disj hne

/-- An outside component is connected. Proof: `famMem_outComps` and
`famComp_conn`. -/
theorem famOutComps_conn {U B T : Finset V} (hT : T ∈ G.outComps U B) :
    ∀ a ∈ T, ∀ b ∈ T, (G.adjGraph T).Reachable a b := by
  obtain ⟨v, -, rfl⟩ := G.famMem_outComps.mp hT
  intro a ha b hb
  exact G.famComp_conn ha hb

-- proof of `famOutComps_edge` by claude-haiku (fallback, compile round 1)
/-- An edge of `G[U \ B]` with an end in an outside component `T` lies inside
`T`. Proof: `T = compVerts (U \ B) w` (`famOutComps_eq`); `mp_ec_compVerts`
gives that every end of `e` is in `T`; `inPi_zero_mono_mem_edgesIn`. -/
theorem famOutComps_edge {U B T : Finset V} (hT : T ∈ G.outComps U B) {e : E}
    (he : e ∈ G.edgesIn (U \ B)) {w : V} (hw : w ∈ G.ends e) (hwT : w ∈ T) :
    e ∈ G.edgesIn T := by
  have hTeq : G.compVerts (U \ B) w = T := G.famOutComps_eq hT hwT
  have hwC : w ∈ G.compVerts (U \ B) w := by
    rw [hTeq]
    exact hwT
  refine G.inPi_zero_mono_mem_edgesIn.mpr fun x hx => ?_
  rw [← hTeq]
  exact (G.mp_ec_compVerts (U \ B) w e he w hw x hx).mp hwC

/-- An outside component of `G[U \ B] ∈ Π_r` has `|E(T)| + 1 ≤ |T| + r`.
Proof: `T = compVerts (U \ B) v` and `famInPi_comp_bound`. -/
theorem famOutComps_bound {r : ℕ} {U B T : Finset V} (hB : G.InPi r (U \ B))
    (hT : T ∈ G.outComps U B) : (G.edgesIn T).card + 1 ≤ T.card + r := by
  obtain ⟨v, hv, rfl⟩ := G.famMem_outComps.mp hT
  exact G.famInPi_comp_bound hB hv

/-- An outside component of `G[U \ B] ∈ Π_r` is itself in `Π_r`. -/
theorem famOutComps_inPi {r : ℕ} {U B T : Finset V} (hB : G.InPi r (U \ B))
    (hT : T ∈ G.outComps U B) : G.InPi r T :=
  G.famInPi_of_conn (G.famOutComps_conn hT) (G.famOutComps_bound hB hT)

/-- Excess of an outside component: `ex(T) = |E(T)| - |T| + 1`. -/
theorem famOutComps_excess {U B T : Finset V} (hT : T ∈ G.outComps U B) :
    G.excess T = ((G.edgesIn T).card : ℤ) - T.card + 1 :=
  G.famExcess_conn (G.famOutComps_nonempty hT) (G.famOutComps_conn hT)

/-! ### The family, `NB`, `alpha`, `Active` and `XS` -/

/-- Membership in `NB`. Proof: `simp [NB]`. -/
theorem famNB_iff {B T : Finset V} {u : V} : u ∈ G.NB B T ↔ u ∈ B ∧ 1 ≤ G.mult u T := by
  simp [NB]

-- proof of `famFamily_C1` by claude-haiku (fallback, compile round 1)
/-- (C1) sets are in the family. Proof: unfold `family`; `mem_union`,
`mem_biUnion`, `mem_image`, `mem_filter`, `mem_product`; witness `T`, `(u, v)`. -/
theorem famFamily_C1 {U B T : Finset V} {u v : V} (hT : T ∈ G.outComps U B)
    (hu : u ∈ G.NB B T) (hv : v ∈ G.NB B T) (huv : u ≠ v) :
    ({FSym.x u, FSym.x v, FSym.z T} : Finset (FSym V E)) ∈ G.family U B := by
  unfold family
  refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨T, hT, ?_⟩))
  exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩

-- proof of `famFamily_C2` by claude-haiku (fallback, compile round 1)
/-- (C2) sets are in the family. Proof: as `famFamily_C1`, second part. -/
theorem famFamily_C2 {U B T : Finset V} {u : V} (hT : T ∈ G.outComps U B)
    (hu : u ∈ G.NB B T) (hc : 2 ≤ G.mult u T ∨ 1 ≤ G.excess T) :
    ({FSym.x u, FSym.z T} : Finset (FSym V E)) ∈ G.family U B := by
  unfold family
  refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨T, hT, ?_⟩))
  exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hc⟩, rfl⟩

-- proof of `famFamily_C3` by claude-haiku (fallback, compile round 1)
open Classical in
/-- (C3) sets are in the family. Proof: unfold `family`; third part,
`mem_image_of_mem`. -/
theorem famFamily_C3 {U B : Finset V} {e : E} (he : e ∈ G.edgesIn B) :
    insert (FSym.a e) ((B.filter (fun v => v ∈ G.ends e)).image FSym.x) ∈ G.family U B := by
  unfold family
  exact mem_union_right _ (mem_image_of_mem _ he)

-- proof of `famFamily_cases` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Every set of the family is of type (C1), (C2) or (C3).
Proof: unfold `family`; `simp only [mem_union, mem_biUnion, mem_image,
mem_filter, mem_product]` and read off the three cases. -/
theorem famFamily_cases {U B : Finset V} {A : Finset (FSym V E)} (hA : A ∈ G.family U B) :
    (∃ T ∈ G.outComps U B, ∃ u ∈ G.NB B T, ∃ v ∈ G.NB B T, u ≠ v ∧
        A = {FSym.x u, FSym.x v, FSym.z T}) ∨
      (∃ T ∈ G.outComps U B, ∃ u ∈ G.NB B T, (2 ≤ G.mult u T ∨ 1 ≤ G.excess T) ∧
        A = {FSym.x u, FSym.z T}) ∨
      (∃ e ∈ G.edgesIn B, A = insert (FSym.a e) ((B.filter (fun v => v ∈ G.ends e)).image FSym.x)) := by
  unfold family at hA
  rcases mem_union.mp hA with h1 | h3
  · rcases mem_union.mp h1 with h1 | h2
    · obtain ⟨T, hT, h⟩ := mem_biUnion.mp h1
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨hp1, hpne⟩ := mem_filter.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp hp1
      exact Or.inl ⟨T, hT, p.1, hu, p.2, hv, hpne, rfl⟩
    · obtain ⟨T, hT, h⟩ := mem_biUnion.mp h2
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      obtain ⟨hu', hc⟩ := mem_filter.mp hu
      exact Or.inr (Or.inl ⟨T, hT, u, hu', hc, rfl⟩)
  · obtain ⟨e, he, rfl⟩ := mem_image.mp h3
    exact Or.inr (Or.inr ⟨e, he, rfl⟩)

-- proof of `famForm_C1` by claude-haiku (fallback, compile round 2)
/-- Form of a (C1) set. Proof: `card_le_three`; the flag filter is `{z T}`
(`filter_insert`, `FSym.isFlag`, `filter_singleton`), `simp`. -/
theorem famForm_C1 (u v : V) (T : Finset V) :
    ({FSym.x u, FSym.x v, FSym.z T} : Finset (FSym V E)).card ≤ 3 ∧
      (({FSym.x u, FSym.x v, FSym.z T} : Finset (FSym V E)).filter (fun y => y.isFlag)).card = 1 := by
  have hf : ({FSym.x u, FSym.x v, FSym.z T} : Finset (FSym V E)).filter (fun y => y.isFlag)
      = {FSym.z T} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, hf⟩
      · subst h; simp [FSym.isFlag] at hf
      · subst h; simp [FSym.isFlag] at hf
      · exact h
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), by simp [FSym.isFlag]⟩
  constructor
  · exact Finset.card_le_three
  · rw [hf, Finset.card_singleton]

-- proof of `famForm_C2` by claude-haiku (fallback, compile round 2)
/-- Form of a (C2) set. Proof: `card_le_two`; the flag filter is `{z T}`. -/
theorem famForm_C2 (u : V) (T : Finset V) :
    ({FSym.x u, FSym.z T} : Finset (FSym V E)).card ≤ 3 ∧
      (({FSym.x u, FSym.z T} : Finset (FSym V E)).filter (fun y => y.isFlag)).card = 1 := by
  have hf : ({FSym.x u, FSym.z T} : Finset (FSym V E)).filter (fun y => y.isFlag)
      = {FSym.z T} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hf⟩
      · subst h; simp [FSym.isFlag] at hf
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, by simp [FSym.isFlag]⟩
  constructor
  · exact Finset.card_le_two.trans (by norm_num)
  · rw [hf, Finset.card_singleton]

-- proof of `famFilter_ends_card` by claude-haiku (fallback, compile round 1)
open Classical in
/-- At most two vertices of `B` are ends of an edge.
Proof: write `G.ends e = s(a, b)` (`Sym2.ind`); the filter is a subset of
`{a, b}` (`Sym2.mem_iff`), and `card_le_two`. -/
theorem famFilter_ends_card (B : Finset V) (e : E) :
    (B.filter (fun v => v ∈ G.ends e)).card ≤ 2 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) :=
    Sym2.ind (f := fun s => ∃ a b, s = s(a, b)) (fun x y => ⟨x, y, rfl⟩) (G.ends e)
  have hsub : B.filter (fun v => v ∈ G.ends e) ⊆ {a, b} := by
    intro v hv
    rw [mem_filter] at hv
    have hv2 : v ∈ s(a, b) := by rw [← hab]; exact hv.2
    rcases Sym2.mem_iff.mp hv2 with h | h <;> simp [h]
  exact (card_le_card hsub).trans card_le_two

-- proof of `famForm_C3` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Form of a (C3) set. Proof: card: `card_insert_le`, `card_image_le` and
`famFilter_ends_card`; the flag filter is `{a e}`: `filter_insert`, and the
filter of the image of `FSym.x` is empty (`filter_eq_empty_iff`, `isFlag`). -/
theorem famForm_C3 (B : Finset V) (e : E) :
    (insert (FSym.a e : FSym V E) ((B.filter (fun v => v ∈ G.ends e)).image (FSym.x (E := E)))).card ≤ 3 ∧
      ((insert (FSym.a e : FSym V E) ((B.filter (fun v => v ∈ G.ends e)).image (FSym.x (E := E)))).filter
        (fun y => y.isFlag)).card = 1 := by
  have hc := G.famFilter_ends_card B e
  have hi := Finset.card_image_le (f := FSym.x (E := E)) (s := B.filter (fun v => v ∈ G.ends e))
  have hins := Finset.card_insert_le (FSym.a e : FSym V E)
    ((B.filter (fun v => v ∈ G.ends e)).image (FSym.x (E := E)))
  have hempty : ((B.filter (fun v => v ∈ G.ends e)).image (FSym.x (E := E))).filter
      (fun y => y.isFlag) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    simp [FSym.isFlag]
  constructor
  · omega
  · rw [Finset.filter_insert, hempty]
    simp [FSym.isFlag]

-- proof of `famAlpha_ge` by claude-haiku (fallback, compile round 1)
/-- `mult u T ≤ α_T(S)` for `u ∈ B \ S`. Proof: unfold `alpha`;
`single_le_sum` (terms are `ℕ`). -/
theorem famAlpha_ge {B S T : Finset V} {u : V} (hu : u ∈ B) (huS : u ∉ S) :
    G.mult u T ≤ G.alpha B S T := by
  unfold alpha
  exact Finset.single_le_sum (f := fun w => G.mult w T) (fun _ _ => Nat.zero_le _)
    (Finset.mem_sdiff.mpr ⟨hu, huS⟩)

-- proof of `famAlpha_ge2` by claude-haiku (fallback, compile round 1)
/-- `mult u T + mult v T ≤ α_T(S)` for distinct `u, v ∈ B \ S`. Proof: unfold
`alpha`; `sum_pair` on `{u, v} ⊆ B \ S` and `sum_le_sum_of_subset`. -/
theorem famAlpha_ge2 {B S T : Finset V} {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huS : u ∉ S)
    (hvS : v ∉ S) (huv : u ≠ v) : G.mult u T + G.mult v T ≤ G.alpha B S T := by
  unfold alpha
  have hsub : ({u, v} : Finset V) ⊆ B \ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; exact Finset.mem_sdiff.mpr ⟨hu, huS⟩
    · rw [Finset.mem_singleton.mp h]; exact Finset.mem_sdiff.mpr ⟨hv, hvS⟩
  have h1 : ∑ w ∈ ({u, v} : Finset V), G.mult w T ≤ ∑ w ∈ B \ S, G.mult w T :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair huv] at h1
  exact h1

/-- An unhit component with two surviving neighbours is active.
Proof: `famNB_iff` gives `mult ≥ 1` for both; `famAlpha_ge2` gives
`α_T(S) ≥ 2`. -/
theorem famActive_C1 {B S T : Finset V} {u v : V} (hdisj : Disjoint T S)
    (hu : u ∈ G.NB B T) (hv : v ∈ G.NB B T) (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v) :
    G.Active B S T := by
  have hu' := G.famNB_iff.mp hu
  have hv' := G.famNB_iff.mp hv
  have := G.famAlpha_ge2 (S := S) (T := T) hu'.1 hv'.1 huS hvS huv
  exact ⟨hdisj, Or.inl (by omega)⟩

/-- An unhit component with a surviving neighbour `u` with `mult u T ≥ 2` or
`ex(T) ≥ 1` is active. Proof: `famAlpha_ge`. -/
theorem famActive_C2 {B S T : Finset V} {u : V} (hdisj : Disjoint T S)
    (hu : u ∈ G.NB B T) (huS : u ∉ S) (hc : 2 ≤ G.mult u T ∨ 1 ≤ G.excess T) :
    G.Active B S T := by
  have hu' := G.famNB_iff.mp hu
  have := G.famAlpha_ge (S := S) (T := T) hu'.1 huS
  rcases hc with hc | hc
  · exact ⟨hdisj, Or.inl (by omega)⟩
  · exact ⟨hdisj, Or.inr ⟨hc, by omega⟩⟩

-- proof of `famXS_x` by claude-haiku (fallback, compile round 1)
/-- `x_v ∈ X_S` for `v ∈ S ∩ B`. Proof: `simp [XS]`. -/
theorem famXS_x {U B S : Finset V} {v : V} (hS : v ∈ S) (hB : v ∈ B) :
    FSym.x v ∈ G.XS U B S := by
  unfold XS
  exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨v, mem_inter.mpr ⟨hS, hB⟩, rfl⟩))

-- proof of `famXS_z` by claude-haiku (fallback, compile round 2)
/-- `z_T ∈ X_S` for `T` hit or active. Proof: `simp [XS]`. -/
theorem famXS_z {U B S T : Finset V} (hT : T ∈ G.outComps U B)
    (h : ¬ Disjoint T S ∨ G.Active B S T) : FSym.z T ∈ G.XS U B S := by
  simp [XS, hT, h]

-- proof of `famXS_a` by claude-haiku (fallback, compile round 1)
/-- `a_e ∈ X_S` for a core edge with no end in `S`. Proof: `simp [XS]`. -/
theorem famXS_a {U B S : Finset V} {e : E} (he : e ∈ G.edgesIn B)
    (h : ∀ v ∈ G.ends e, v ∉ S) : FSym.a e ∈ G.XS U B S := by
  unfold XS
  exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, h⟩, rfl⟩)

-- proof of `famXS_x_mem` by claude-haiku (fallback, compile round 1)
/-- `x_v ∈ X_S` only for `v ∈ S ∩ B`. Proof: `simp [XS]` (the `z` and `a`
parts contain no `x`). -/
theorem famXS_x_mem {U B S : Finset V} {v : V} (h : FSym.x v ∈ G.XS U B S) :
    v ∈ S ∧ v ∈ B := by
  unfold XS at h
  rcases mem_union.mp h with h1 | h3
  · rcases mem_union.mp h1 with h2 | h4
    · obtain ⟨w, hw, hwx⟩ := mem_image.mp h2
      rw [FSym.x.inj hwx] at hw
      exact mem_inter.mp hw
    · obtain ⟨T, _, hTx⟩ := mem_image.mp h4
      cases hTx
  · obtain ⟨e, _, hex⟩ := mem_image.mp h3
    cases hex

/-! ### Hitting the family -/

-- proof of `famHits_C1` by claude-haiku (fallback, compile round 1)
/-- A set hitting the family but missing `z_T` contains `x_u` or `x_v` for
distinct `u, v ∈ N_B(T)`. Proof: `hX` on the (C1) set (`famFamily_C1`);
`simp` on the membership in `{x u, x v, z T}`. -/
theorem famHits_C1 {U B T : Finset V} {X : Finset (FSym V E)} (hX : Hits X (G.family U B))
    (hT : T ∈ G.outComps U B) (hz : FSym.z T ∉ X) {u v : V} (hu : u ∈ G.NB B T)
    (hv : v ∈ G.NB B T) (huv : u ≠ v) : FSym.x u ∈ X ∨ FSym.x v ∈ X := by
  obtain ⟨y, hy, hyX⟩ := hX _ (G.famFamily_C1 hT hu hv huv)
  rcases Finset.mem_insert.mp hy with h | h
  · left
    rw [← h]
    exact hyX
  · rcases Finset.mem_insert.mp h with h | h
    · right
      rw [← h]
      exact hyX
    · rw [Finset.mem_singleton.mp h] at hyX
      exact absurd hyX hz

-- proof of `famHits_C2` by claude-haiku (fallback, compile round 1)
/-- A set hitting the family but missing `z_T` contains `x_u` for `u ∈ N_B(T)`
with `mult u T ≥ 2` or `ex(T) ≥ 1`. Proof: `hX` on the (C2) set
(`famFamily_C2`). -/
theorem famHits_C2 {U B T : Finset V} {X : Finset (FSym V E)} (hX : Hits X (G.family U B))
    (hT : T ∈ G.outComps U B) (hz : FSym.z T ∉ X) {u : V} (hu : u ∈ G.NB B T)
    (hc : 2 ≤ G.mult u T ∨ 1 ≤ G.excess T) : FSym.x u ∈ X := by
  obtain ⟨y, hy, hyX⟩ := hX _ (G.famFamily_C2 hT hu hc)
  rcases Finset.mem_insert.mp hy with h | h
  · rw [← h]
    exact hyX
  · rw [Finset.mem_singleton.mp h] at hyX
    exact absurd hyX hz

-- proof of `famHits_C3` by claude-haiku (fallback, compile round 1)
/-- A set hitting the family but missing `a_e` contains `x_v` for an end
`v ∈ B` of `e`. Proof: `hX` on the (C3) set (`famFamily_C3`); `mem_insert`,
`mem_image`, `mem_filter`. -/
theorem famHits_C3 {U B : Finset V} {X : Finset (FSym V E)} (hX : Hits X (G.family U B))
    {e : E} (he : e ∈ G.edgesIn B) (ha : FSym.a e ∉ X) :
    ∃ v ∈ B, v ∈ G.ends e ∧ FSym.x v ∈ X := by
  obtain ⟨y, hy, hyX⟩ := hX _ (G.famFamily_C3 he)
  rcases Finset.mem_insert.mp hy with h | h
  · rw [h] at hyX
    exact absurd hyX ha
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hvB, hvE⟩ := Finset.mem_filter.mp hv
    exact ⟨v, hvB, hvE, hyX⟩

-- proof of `famAlpha_le_one` by claude-haiku (fallback, compile round 2)
/-- If `X` hits the family, misses `z_T` and contains no `x_u` with
`u ∈ B \ S`, then `α_T(S) ≤ 1`.
Proof: `famSum_le_one` on `alpha`: a term `mult u T ≥ 2` would give
`x_u ∈ X` by `famHits_C2` (`u ∈ N_B(T)` by `famNB_iff`); two distinct
`u, v` with nonzero terms would give `x_u` or `x_v ∈ X` by `famHits_C1`. -/
theorem famAlpha_le_one {U B S T : Finset V} {X : Finset (FSym V E)}
    (hX : Hits X (G.family U B)) (hT : T ∈ G.outComps U B) (hz : FSym.z T ∉ X)
    (hxS : ∀ u ∈ B \ S, FSym.x u ∉ X) : G.alpha B S T ≤ 1 := by
  unfold alpha
  refine famSum_le_one (B \ S) (fun u => G.mult u T) ?_ ?_
  · intro u hu
    show G.mult u T ≤ 1
    have hu' := Finset.mem_sdiff.mp hu
    by_contra hlt
    have hNB : u ∈ G.NB B T := by
      unfold NB
      exact Finset.mem_filter.mpr ⟨hu'.1, by omega⟩
    exact hxS u hu (G.famHits_C2 hX hT hz hNB (Or.inl (by omega)))
  · intro u hu v hv hu1 hv1
    have hu1' : 1 ≤ G.mult u T := hu1
    have hv1' : 1 ≤ G.mult v T := hv1
    by_contra huv
    have hu' := Finset.mem_sdiff.mp hu
    have hv' := Finset.mem_sdiff.mp hv
    have hNBu : u ∈ G.NB B T := by
      unfold NB
      exact Finset.mem_filter.mpr ⟨hu'.1, hu1'⟩
    have hNBv : v ∈ G.NB B T := by
      unfold NB
      exact Finset.mem_filter.mpr ⟨hv'.1, hv1'⟩
    rcases G.famHits_C1 hX hT hz hNBu hNBv huv with h | h
    · exact hxS u hu h
    · exact hxS v hv h

-- proof of `famAlpha_tree` by claude-haiku (fallback, compile round 2)
/-- Under the hypotheses of `famAlpha_le_one`, if `α_T(S) ≥ 1` then
`ex(T) ≤ 0`. Proof: a nonzero term of `alpha` (`exists_ne_zero_of_sum_ne_zero`
or `sum_pos`-style) gives `u ∈ B \ S` with `mult u T ≥ 1`; if `ex(T) ≥ 1`,
`famHits_C2` gives `x_u ∈ X`, contradicting `hxS`. -/
theorem famAlpha_tree {U B S T : Finset V} {X : Finset (FSym V E)}
    (hX : Hits X (G.family U B)) (hT : T ∈ G.outComps U B) (hz : FSym.z T ∉ X)
    (hxS : ∀ u ∈ B \ S, FSym.x u ∉ X) (h1 : 1 ≤ G.alpha B S T) : G.excess T ≤ 0 := by
  by_contra hex
  have hex1 : 1 ≤ G.excess T := by omega
  have hsum : ∑ w ∈ B \ S, G.mult w T ≠ 0 := by
    unfold alpha at h1
    omega
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hne' : G.mult u T ≠ 0 := hne
  have hu' := Finset.mem_sdiff.mp hu
  have hNB : u ∈ G.NB B T := by
    unfold NB
    exact Finset.mem_filter.mpr ⟨hu'.1, by omega⟩
  exact hxS u hu (G.famHits_C2 hX hT hz hNB (Or.inr hex1))

/-! ### Counting `X_S` (`lem:family`(a)) -/

-- proof of `famXS_card` by claude-haiku (fallback, compile round 1)
open Classical in
/-- `|X_S| ≤ |S ∩ B| + |Hit| + |Act| + |Ecore|`.
Proof: unfold `XS`; `card_union_le` twice and `card_image_le` three times;
the `z`-filter `(¬ Disjoint T S ∨ Active)` is `Hit ∪ Act` (`filter_or`), and
`card_union_le`. -/
theorem famXS_card (U B S : Finset V) :
    (G.XS U B S).card ≤ (S ∩ B).card + ((G.outComps U B).filter (fun T => ¬ Disjoint T S)).card +
      ((G.outComps U B).filter (fun T => G.Active B S T)).card +
      ((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S)).card := by
  unfold XS
  have hF : ((G.outComps U B).filter (fun T => ¬ Disjoint T S ∨ G.Active B S T)) ⊆
      ((G.outComps U B).filter (fun T => ¬ Disjoint T S)) ∪
        ((G.outComps U B).filter (fun T => G.Active B S T)) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hT.2 with h | h
    · exact Or.inl ⟨hT.1, h⟩
    · exact Or.inr ⟨hT.1, h⟩
  have hA := Finset.card_image_le (s := S ∩ B) (f := (FSym.x : V → FSym V E))
  have hB1 := Finset.card_image_le
    (s := (G.outComps U B).filter (fun T => ¬ Disjoint T S ∨ G.Active B S T))
    (f := (FSym.z : Finset V → FSym V E))
  have hB2 := Finset.card_le_card hF
  have hB3 := Finset.card_union_le ((G.outComps U B).filter (fun T => ¬ Disjoint T S))
    ((G.outComps U B).filter (fun T => G.Active B S T))
  have hC := Finset.card_image_le
    (s := (G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S)) (f := (FSym.a : E → FSym V E))
  have h1 := Finset.card_union_le
    ((S ∩ B).image (FSym.x : V → FSym V E) ∪
      ((G.outComps U B).filter (fun T => ¬ Disjoint T S ∨ G.Active B S T)).image
        (FSym.z : Finset V → FSym V E))
    (((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S)).image (FSym.a : E → FSym V E))
  have h2 := Finset.card_union_le ((S ∩ B).image (FSym.x : V → FSym V E))
    (((G.outComps U B).filter (fun T => ¬ Disjoint T S ∨ G.Active B S T)).image
      (FSym.z : Finset V → FSym V E))
  omega

-- proof of `famHit_card` by claude-haiku (fallback, compile round 1)
/-- Hit components are at most `|S \ B|`.
Proof: `famCard_le_of_disjoint_meets` with `R = S \ B`: distinct outside
components are disjoint (`famOutComps_disj`), and a hit `T` meets `S` in a
vertex of `T ⊆ U \ B` (`famOutComps_sub`), so `T ∩ (S \ B)` is nonempty
(`not_disjoint_iff`). -/
theorem famHit_card (U B S : Finset V) :
    ((G.outComps U B).filter (fun T => ¬ Disjoint T S)).card ≤ (S \ B).card := by
  refine famCard_le_of_disjoint_meets _ (S \ B) ?_ ?_
  · intro T hT T' hT' hne
    exact G.famOutComps_disj (mem_filter.mp hT).1 (mem_filter.mp hT').1 hne
  · intro T hT
    obtain ⟨x, hxT, hxS⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hT).2
    have hxU := G.famOutComps_sub (mem_filter.mp hT).1 hxT
    exact ⟨x, mem_inter.mpr ⟨hxT, mem_sdiff.mpr ⟨hxS, (mem_sdiff.mp hxU).2⟩⟩⟩

-- proof of `famW_sub` by claude-haiku (fallback, compile round 1)
open Classical in
/-- `W = (B \ S) ∪ ⋃ Act ⊆ U \ S`. Proof: `B ⊆ U`; an active `T` is in
`U \ B` (`famOutComps_sub`) and disjoint from `S` (first part of `Active`). -/
theorem famW_sub {U B : Finset V} (hBU : B ⊆ U) (S : Finset V) :
    (B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id ⊆ U \ S := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_sdiff.mpr ⟨hBU (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  · obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp h
    have hsub := G.famOutComps_sub (mem_filter.mp hT).1
    have hxU := (mem_sdiff.mp (hsub hxT)).1
    have hact := (mem_filter.mp hT).2
    unfold Active at hact
    have hxS : x ∉ S := fun hxS => disjoint_left.mp hact.1 hxT hxS
    exact mem_sdiff.mpr ⟨hxU, hxS⟩

-- proof of `famW_meets` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Every component of `G[W]` contains a vertex of `B \ S`.
Proof: for `v ∈ B \ S` take `v`. For `v` in an active `T`: `α_T(S) ≥ 1`, so
some `u ∈ B \ S` has `mult u T ≥ 1` (a nonzero term of the sum), i.e. an edge
with ends `s(u, y)`, `y ∈ T` (`card_pos`, `famMem_edgesBetween`). Then `v`
reaches `y` in `G[T]` (`famOutComps_conn`), hence in `G[W]` (`famReach_mono`),
and `y ~ u` in `G[W]` (`u ≠ y` since `u ∈ B`, `y ∉ B`). -/
theorem famW_meets (U B S : Finset V) :
    G.MeetsAllComps ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id)
      (B \ S) := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact ⟨v, h, SimpleGraph.Reachable.refl _⟩
  · obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h
    have hTo := (mem_filter.mp hT).1
    have hact := (mem_filter.mp hT).2
    unfold Active at hact
    have hα : 1 ≤ G.alpha B S T := by
      obtain ⟨-, h2⟩ := hact
      rcases h2 with h2 | ⟨-, h2⟩ <;> omega
    unfold alpha at hα
    have hsum : ∑ w ∈ B \ S, G.mult w T ≠ 0 := by omega
    obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hne' : G.mult u T ≠ 0 := hne
    have hpos : 0 < (G.edgesBetween {u} T).card := by
      unfold mult at hne'
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    obtain ⟨x, hx, y, hy, hends⟩ := G.famMem_edgesBetween.mp he
    rw [Finset.mem_singleton.mp hx] at hends
    have hsub := G.famOutComps_sub hTo
    have hyB : y ∉ B := (mem_sdiff.mp (hsub hy)).2
    have huB : u ∈ B := (mem_sdiff.mp hu).1
    have hne_uy : u ≠ y := fun h => hyB (h ▸ huB)
    have hTW : T ⊆ (B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id :=
      fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨T, hT, hz⟩)
    have hyW := hTW hy
    have hadj : (G.adjGraph ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id)).Adj u y :=
      ⟨mem_union_left _ hu, hyW, hne_uy, e, hends⟩
    have hvy := G.famReach_mono hTW (G.famOutComps_conn hTo v hvT y hy)
    exact ⟨u, hu, hvy.trans hadj.reachable.symm⟩

-- proof of `famW_card` by claude-haiku (fallback, compile round 2)
open Classical in
/-- `|W| = |B \ S| + Σ_{T ∈ Act} |T|`.
Proof: `card_union_of_disjoint` (an active `T ⊆ U \ B` misses `B`) and
`card_biUnion` (distinct active components are disjoint,
`famOutComps_disj`). -/
theorem famW_card (U B S : Finset V) :
    ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id).card =
      (B \ S).card + ∑ T ∈ (G.outComps U B).filter (fun T => G.Active B S T), T.card := by
  have hdisj : Disjoint (B \ S)
      (((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx'
    have hsub := G.famOutComps_sub (Finset.mem_filter.mp hT).1 hxT
    exact (Finset.mem_sdiff.mp hsub).2 (Finset.mem_sdiff.mp hx).1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion]
  · rfl
  · intro T hT T' hT' hne
    exact G.famOutComps_disj (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT').1 hne

-- proof of `famAct_term` by claude-haiku (fallback, compile round 1)
/-- An active component has `|T| + 1 ≤ |E(T)| + α_T(S)`.
Proof: `famOutComps_excess` and `excess_nonneg` give
`|E(T)| + 1 ≥ |T|`; then the two cases of `Active` (`α ≥ 2`, or `ex(T) ≥ 1`
and `α ≥ 1`); `omega` after `push_cast`. -/
theorem famAct_term {U B S T : Finset V} (hT : T ∈ G.outComps U B) (hA : G.Active B S T) :
    T.card + 1 ≤ (G.edgesIn T).card + G.alpha B S T := by
  obtain ⟨-, h⟩ := hA
  have h1 := G.famOutComps_excess hT
  have h2 := G.excess_nonneg T
  rcases h with h | ⟨h3, h4⟩
  · omega
  · omega

theorem famAtt_card_mem {T : Finset V} {w : V} {e : E} (h : e ∈ G.edgesBetween {w} T) :
    ∃ y ∈ T, G.ends e = s(w, y) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp h).2
  rw [Finset.mem_singleton] at hx
  subst hx
  exact ⟨y, hy, hxy⟩

-- proof of `famAtt_card` by claude-haiku (fallback, compile round 1)
/-- The surviving attachment edges of an outside component number `α_T(S)`.
Proof: unfold `alpha`, `mult`; `card_biUnion`: for distinct `u, u' ∈ B`
the sets `edgesBetween {u} T`, `edgesBetween {u'} T` are disjoint, since
`s(u, y) = s(u', y')` with `y, y' ∈ T ⊆ U \ B` forces `u = u'`
(`Sym2.eq_iff`; `u = y'` is impossible as `u ∈ B`). -/
theorem famAtt_card {U B T : Finset V} (hT : T ∈ G.outComps U B) (S : Finset V) :
    ((B \ S).biUnion (fun u => G.edgesBetween {u} T)).card = G.alpha B S T := by
  have hsub := G.famOutComps_sub hT
  have hdisj : ∀ u ∈ B \ S, ∀ u' ∈ B \ S, u ≠ u' →
      Disjoint (G.edgesBetween {u} T) (G.edgesBetween {u'} T) := by
    intro u hu u' _ hne
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨y, hy, hye⟩ := G.famAtt_card_mem he
    obtain ⟨y', hy', hye'⟩ := G.famAtt_card_mem he'
    rw [hye] at hye'
    rcases Sym2.eq_iff.mp hye' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1
    · exact (Finset.mem_sdiff.mp (hsub hy')).2 (h1 ▸ (Finset.mem_sdiff.mp hu).1)
  exact Finset.card_biUnion hdisj

-- proof of `famPT_card` by claude-haiku (fallback, compile round 1)
/-- `|E(T)| + α_T(S) ≤ |PT T|`.
Proof: `G.edgesIn T` and the attachment edges `(B \ S).biUnion
(edgesBetween {·} T)` are disjoint (an attachment edge has an end in `B`,
outside `T`) subsets of `PT T`; `famAtt_card`, `card_union_of_disjoint`,
`card_le_card`. -/
theorem famPT_card {U B T : Finset V} (hT : T ∈ G.outComps U B) (S : Finset V) :
    (G.edgesIn T).card + G.alpha B S T ≤
      ((G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T)).card := by
  have hsub := G.famOutComps_sub hT
  have hatt := G.famAtt_card hT S
  have hdisjB : Disjoint (G.edgesIn T) ((B \ S).biUnion (fun u => G.edgesBetween {u} T)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨u, hu, he2⟩ := Finset.mem_biUnion.mp he'
    obtain ⟨x, hx, y, _, hxy⟩ := (Finset.mem_filter.mp he2).2
    rw [Finset.mem_singleton] at hx
    rw [hx] at hxy
    have huT : u ∈ T := (Finset.mem_filter.mp he).2 u (by rw [hxy]; exact Sym2.mem_mk_left _ _)
    exact (Finset.mem_sdiff.mp (hsub huT)).2 (Finset.mem_sdiff.mp hu).1
  rw [← hatt, ← Finset.card_union_of_disjoint hdisjB]
  apply Finset.card_le_card
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · have hE := (Finset.mem_filter.mp he).2
    obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) := Sym2.exists.mp ⟨G.ends e, rfl⟩
    have ha : a ∈ T := hE a (by rw [hab]; exact Sym2.mem_mk_left _ _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun v hv => ?_⟩,
      a, by rw [hab]; exact Sym2.mem_mk_left _ _, ha⟩
    exact Finset.mem_union_left _ (hE v hv)
  · obtain ⟨u, hu, he2⟩ := Finset.mem_biUnion.mp he
    obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp he2).2
    rw [Finset.mem_singleton] at hx
    rw [hx] at hxy
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun v hv => ?_⟩,
      y, by rw [hxy]; exact Sym2.mem_mk_right _ _, hy⟩
    rw [hxy] at hv
    rcases Sym2.mem_iff.mp hv with h | h
    · rw [h]; exact Finset.mem_union_right _ hu
    · rw [h]; exact Finset.mem_union_left _ hy

-- proof of `famPT_sub` by claude-haiku (fallback, compile round 2)
open Classical in
/-- `PT T ⊆ E(W)` for an active `T`. Proof: `T ∪ (B \ S) ⊆ W`,
`famEdgesIn_mono`. -/
theorem famPT_sub {U B S T : Finset V} (hT : T ∈ (G.outComps U B).filter (fun T => G.Active B S T)) :
    (G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T) ⊆
      G.edgesIn ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id) := by
  have hsubW : T ∪ (B \ S) ⊆
      (B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨T, hT, h⟩
    · exact Finset.mem_union_left _ h
  intro e he
  exact G.famEdgesIn_mono hsubW (Finset.mem_filter.mp he).1

-- proof of `famEcore_sub` by claude-haiku (fallback, compile round 1)
open Classical in
/-- `Ecore ⊆ E(W)`. Proof: an edge of `G[B]` with no end in `S` is in
`G[B \ S]`, and `B \ S ⊆ W`. -/
theorem famEcore_sub (U B S : Finset V) :
    (G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S) ⊆
      G.edgesIn ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id) := by
  intro e he
  have hBe := (Finset.mem_filter.mp he).1
  have hSe := (Finset.mem_filter.mp he).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun v hv => ?_⟩
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hBe).2 v hv, hSe v hv⟩)

-- proof of `famPT_disj` by claude-haiku (fallback, compile round 1)
/-- `PT T` and `PT T'` are disjoint for distinct outside components.
Proof: a common edge has an end in `T` and an end in `T'`; the latter is in
`T ∪ (B \ S)` but not in `B` (`T' ⊆ U \ B`), so in `T`, contradicting
`famOutComps_disj`. -/
theorem famPT_disj {U B S T T' : Finset V} (hT : T ∈ G.outComps U B)
    (hT' : T' ∈ G.outComps U B) (hne : T ≠ T') :
    Disjoint ((G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T))
      ((G.edgesIn (T' ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T')) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨v, hv, hvT⟩ := (Finset.mem_filter.mp he).2
  have hdisj := G.famOutComps_disj hT hT' hne
  have hvn : v ∉ B := (Finset.mem_sdiff.mp (G.famOutComps_sub hT hvT)).2
  have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2 v hv
  rcases Finset.mem_union.mp hall with h | h
  · exact Finset.disjoint_left.mp hdisj hvT h
  · exact absurd (Finset.mem_sdiff.mp h).1 hvn

-- proof of `famEcore_PT_disj` by claude-haiku (fallback, compile round 1)
/-- `Ecore` and `PT T` are disjoint. Proof: a core edge has all ends in `B`,
an edge of `PT T` has an end in `T ⊆ U \ B`. -/
theorem famEcore_PT_disj {U B S T : Finset V} (hT : T ∈ G.outComps U B) :
    Disjoint ((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S))
      ((G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨v, hv, hvT⟩ := (Finset.mem_filter.mp he').2
  have hvB : v ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 v hv
  exact (Finset.mem_sdiff.mp (G.famOutComps_sub hT hvT)).2 hvB

-- proof of `famW_edges` by claude-haiku (fallback, compile round 2)
open Classical in
/-- `|Ecore| + Σ_{T ∈ Act} |PT T| ≤ |E(W)|`.
Proof: `Ecore ∪ Act.biUnion PT ⊆ E(W)` (`famEcore_sub`, `famPT_sub`); the
union is disjoint (`famEcore_PT_disj`, `disjoint_biUnion_right`) and the
`PT T` are pairwise disjoint (`famPT_disj`); `card_union_of_disjoint`,
`card_biUnion`, `card_le_card`. -/
theorem famW_edges (U B S : Finset V) :
    ((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S)).card +
        ∑ T ∈ (G.outComps U B).filter (fun T => G.Active B S T),
          ((G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T)).card ≤
      (G.edgesIn ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id)).card := by
  have hpair : ∀ T ∈ (G.outComps U B).filter (fun T => G.Active B S T),
      ∀ T' ∈ (G.outComps U B).filter (fun T => G.Active B S T), T ≠ T' →
      Disjoint ((G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T))
        ((G.edgesIn (T' ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T')) :=
    fun T hT T' hT' hne =>
      G.famPT_disj (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT').1 hne
  have hcard := Finset.card_biUnion hpair
  have hdisj : Disjoint ((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S))
      (((G.outComps U B).filter (fun T => G.Active B S T)).biUnion
        (fun T => (G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T))) :=
    by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨T, hT, he2⟩ := Finset.mem_biUnion.mp he'
      exact Finset.disjoint_left.mp
        (G.famEcore_PT_disj (S := S) (Finset.mem_filter.mp hT).1) he he2
  have hsubW : ((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S)) ∪
      (((G.outComps U B).filter (fun T => G.Active B S T)).biUnion
        (fun T => (G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T))) ⊆
      G.edgesIn ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id) :=
    Finset.union_subset (G.famEcore_sub U B S)
      (Finset.biUnion_subset.mpr fun T hT => G.famPT_sub hT)
  rw [← hcard, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsubW

open Classical in
/-- The key count: `|Ecore| + |Act| + |W| ≤ |E(W)| + |B \ S|`.
Proof: `famW_card`, `famW_edges`, and for `T ∈ Act`
`|T| + 1 ≤ |E(T)| + α_T(S) ≤ |PT T|` (`famAct_term`, `famPT_card`) summed
with `sum_le_sum`; `sum_add_distrib`, `card_eq_sum_ones`; `omega`. -/
theorem famW_key (U B S : Finset V) :
    ((G.edgesIn B).filter (fun e => ∀ v ∈ G.ends e, v ∉ S)).card +
        ((G.outComps U B).filter (fun T => G.Active B S T)).card +
        ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id).card ≤
      (G.edgesIn ((B \ S) ∪ ((G.outComps U B).filter (fun T => G.Active B S T)).biUnion id)).card +
        (B \ S).card := by
  have hW := G.famW_card U B S
  have hE := G.famW_edges U B S
  have hsum : ∑ T ∈ (G.outComps U B).filter (fun T => G.Active B S T), (T.card + 1) ≤
      ∑ T ∈ (G.outComps U B).filter (fun T => G.Active B S T),
        ((G.edgesIn (T ∪ (B \ S))).filter (fun e => ∃ v ∈ G.ends e, v ∈ T)).card := by
    apply sum_le_sum
    intro T hT
    have hT' := mem_filter.mp hT
    exact (G.famAct_term hT'.1 hT'.2).trans (G.famPT_card hT'.1 S)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
  omega

/-! ### `lem:family`(b) -/

-- proof of `famQp_mem` by claude-haiku (fallback, compile round 1)
/-- Membership in `Qp`. Proof: `simp [Qp]`. -/
theorem famQp_mem {B : Finset V} {F' : Finset (Finset (FSym V E))} {Q : Finset V} :
    Q ∈ Qp B F' ↔
      ∃ A ∈ F', (∀ y ∈ A, y.isFlag = false) ∧ B.filter (fun v => FSym.x v ∈ A) = Q := by
  unfold Qp
  constructor
  · intro h
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hA', hf⟩ := Finset.mem_filter.mp hA
    exact ⟨A, hA', hf, rfl⟩
  · rintro ⟨A, hA, hf, rfl⟩
    exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hf⟩, rfl⟩

-- proof of `famFlag_unique` by claude-haiku (fallback, compile round 1)
/-- A set of `F'` (a subset of a set with exactly one flag) has at most one
flag. Proof: `hsub` gives `A ⊆ A₀ ∈ 𝓕`; `y, y'` are in
`A₀.filter isFlag`, which has one element (`hform`, `card_eq_one`). -/
theorem famFlag_unique {𝓕 F' : Finset (Finset (FSym V E))}
    (hform : ∀ A ∈ 𝓕, A.card ≤ 3 ∧ (A.filter (fun y => y.isFlag)).card = 1)
    (hsub : ∀ A ∈ F', ∃ A₀ ∈ 𝓕, A ⊆ A₀) {A : Finset (FSym V E)} (hA : A ∈ F')
    {y y' : FSym V E} (hy : y ∈ A) (hy' : y' ∈ A) (hf : y.isFlag = true)
    (hf' : y'.isFlag = true) : y = y' := by
  obtain ⟨A₀, hA₀, hsA⟩ := hsub A hA
  have hcard := (hform A₀ hA₀).2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have h1 : y ∈ A₀.filter (fun y => y.isFlag) := Finset.mem_filter.mpr ⟨hsA hy, hf⟩
  have h2 : y' ∈ A₀.filter (fun y => y.isFlag) := Finset.mem_filter.mpr ⟨hsA hy', hf'⟩
  rw [ha, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

-- proof of `famFlagFree_card` by claude-haiku (fallback, compile round 2)
/-- A flag-free set of `F'` has at most two elements. Proof: `A ⊆ A₀` misses
the flag of `A₀`, so `A ⊆ A₀.filter (¬ isFlag)`, whose size is
`|A₀| - 1 ≤ 2` (`card_filter_add_card_filter_not`, `hform`). -/
theorem famFlagFree_card {𝓕 F' : Finset (Finset (FSym V E))}
    (hform : ∀ A ∈ 𝓕, A.card ≤ 3 ∧ (A.filter (fun y => y.isFlag)).card = 1)
    (hsub : ∀ A ∈ F', ∃ A₀ ∈ 𝓕, A ⊆ A₀) {A : Finset (FSym V E)} (hA : A ∈ F')
    (hfree : ∀ y ∈ A, y.isFlag = false) : A.card ≤ 2 := by
  obtain ⟨A₀, hA₀, hsA⟩ := hsub A hA
  obtain ⟨hle, hone⟩ := hform A₀ hA₀
  have hsplit := Finset.card_filter_add_card_filter_not (s := A₀)
    (fun y : FSym V E => y.isFlag = true)
  have hsubF : A ⊆ A₀.filter (fun y => ¬ (y.isFlag = true)) := fun y hy =>
    Finset.mem_filter.mpr ⟨hsA hy, by simp [hfree y hy]⟩
  have h2 := Finset.card_le_card hsubF
  omega

-- proof of `famQ_card_le` by claude-haiku (fallback, compile round 1)
/-- `|{v ∈ B : x_v ∈ A}| ≤ |A|`. Proof: `card_le_card_of_injOn FSym.x`
(`FSym.x` is injective). -/
theorem famQ_card_le (B : Finset V) (A : Finset (FSym V E)) :
    (B.filter (fun v => FSym.x v ∈ A)).card ≤ A.card := by
  refine Finset.card_le_card_of_injOn FSym.x ?_ ?_
  · intro v hv
    exact (Finset.mem_filter.mp hv).2
  · intro a _ b _ hab
    exact FSym.x.inj hab

-- proof of `famMem_keptComps` by claude-haiku (fallback, compile round 1)
/-- Membership in `keptComps`. Proof: `simp [keptComps]`. -/
theorem famMem_keptComps {U B T : Finset V} {F' : Finset (Finset (FSym V E))} :
    T ∈ G.keptComps U B F' ↔ T ∈ G.outComps U B ∧ ∃ A ∈ F', FSym.z T ∈ A := by
  unfold keptComps
  exact Finset.mem_filter

-- proof of `famMem_keptCore` by claude-haiku (fallback, compile round 1)
/-- Membership in `keptCore`. Proof: `simp [keptCore]`. -/
theorem famMem_keptCore {B : Finset V} {F' : Finset (Finset (FSym V E))} {e : E} :
    e ∈ G.keptCore B F' ↔ e ∈ G.edgesIn B ∧ ∃ A ∈ F', FSym.a e ∈ A := by
  unfold keptCore
  exact Finset.mem_filter

-- proof of `famKeptComps_card` by claude-haiku (fallback, compile round 2)
open Classical in
/-- Kept components inject into the sets of `F'` carrying their flag.
Proof: `famCard_le_witness` with `P T A := z_T ∈ A` (witness from
`famMem_keptComps`; uniqueness from `famFlag_unique` and `FSym.z.inj`);
`convert` for the decidability instance. -/
theorem famKeptComps_card {U B : Finset V} {F' : Finset (Finset (FSym V E))}
    (hform : ∀ A ∈ G.family U B, A.card ≤ 3 ∧ (A.filter (fun y => y.isFlag)).card = 1)
    (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀) :
    (G.keptComps U B F').card ≤
      (F'.filter (fun A => ∃ T ∈ G.keptComps U B F', FSym.z T ∈ A)).card := by
  have hex : ∀ T ∈ G.keptComps U B F', ∃ A ∈ F', FSym.z T ∈ A :=
    fun T hT => (G.famMem_keptComps.mp hT).2
  have huniq : ∀ T ∈ G.keptComps U B F', ∀ T' ∈ G.keptComps U B F', ∀ A ∈ F',
      FSym.z T ∈ A → FSym.z T' ∈ A → T = T' := by
    intro T _ T' _ A hA h1 h2
    have hz := famFlag_unique hform hsub hA h1 h2 rfl rfl
    exact FSym.z.inj hz
  convert famCard_le_witness (G.keptComps U B F') F' (fun T A => FSym.z T ∈ A) hex huniq using 2
  ext A
  simp

-- proof of `famKeptCore_card` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Kept core edges inject into the sets of `F'` carrying their flag.
Proof: as `famKeptComps_card` with `P e A := a_e ∈ A`, `FSym.a.inj`. -/
theorem famKeptCore_card {U B : Finset V} {F' : Finset (Finset (FSym V E))}
    (hform : ∀ A ∈ G.family U B, A.card ≤ 3 ∧ (A.filter (fun y => y.isFlag)).card = 1)
    (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀) :
    (G.keptCore B F').card ≤
      (F'.filter (fun A => ∃ e ∈ G.keptCore B F', FSym.a e ∈ A)).card := by
  have hex : ∀ e ∈ G.keptCore B F', ∃ A ∈ F', FSym.a e ∈ A :=
    fun e he => (G.famMem_keptCore.mp he).2
  have huniq : ∀ e ∈ G.keptCore B F', ∀ e' ∈ G.keptCore B F', ∀ A ∈ F',
      FSym.a e ∈ A → FSym.a e' ∈ A → e = e' := by
    intro e _ e' _ A hA h1 h2
    have hz := famFlag_unique hform hsub hA h1 h2 rfl rfl
    exact FSym.a.inj hz
  convert famCard_le_witness (G.keptCore B F') F' (fun e A => FSym.a e ∈ A) hex huniq using 2
  ext A
  simp

-- proof of `famQp_card_le` by claude-haiku (fallback, compile round 1)
open Classical in
/-- `|Q'|` is at most the number of flag-free sets of `F'`. Proof: unfold
`Qp`; `card_image_le` (and `convert` for the instance if needed). -/
theorem famQp_card_le (B : Finset V) (F' : Finset (Finset (FSym V E))) :
    (Qp B F').card ≤ (F'.filter (fun A => ∀ y ∈ A, y.isFlag = false)).card := by
  unfold Qp
  exact Finset.card_image_le

-- proof of `famKept_three` by claude-haiku (fallback, compile round 1)
open Classical in
/-- The three kinds of sets of `F'` (with a kept-component flag, with a
kept-core flag, flag-free) are disjoint, so they number at most `|F'|`.
Proof: `famCard_three_filters`; a set with `z_T` and `a_e` contradicts
`famFlag_unique` (`FSym.noConfusion`); a flag-free set contains neither
(`isFlag` of `z T`, `a e` is `true`). -/
theorem famKept_three {U B : Finset V} {F' : Finset (Finset (FSym V E))}
    (hform : ∀ A ∈ G.family U B, A.card ≤ 3 ∧ (A.filter (fun y => y.isFlag)).card = 1)
    (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀) :
    (F'.filter (fun A => ∃ T ∈ G.keptComps U B F', FSym.z T ∈ A)).card +
        (F'.filter (fun A => ∃ e ∈ G.keptCore B F', FSym.a e ∈ A)).card +
        (F'.filter (fun A => ∀ y ∈ A, y.isFlag = false)).card ≤ F'.card := by
  refine famCard_three_filters F' _ _ _ ?_ ?_ ?_
  · intro A hA hP hQ
    obtain ⟨T, _, h1⟩ := hP
    obtain ⟨e, _, h2⟩ := hQ
    have h := famFlag_unique hform hsub hA h1 h2 rfl rfl
    cases h
  · intro A _ hP hR
    obtain ⟨T, _, h1⟩ := hP
    have h := hR _ h1
    simp [FSym.isFlag] at h
  · intro A _ hQ hR
    obtain ⟨e, _, h2⟩ := hQ
    have h := hR _ h2
    simp [FSym.isFlag] at h

-- proof of `famVerts_sub` by claude-haiku (fallback, compile round 1)
/-- `V(G') ⊆ U`. Proof: unfold `vertsG'`; `B ⊆ U`, and a kept component is
an outside component (`famMem_keptComps`), so in `U \ B` (`famOutComps_sub`). -/
theorem famVerts_sub {U B : Finset V} (hBU : B ⊆ U) (F' : Finset (Finset (FSym V E))) :
    G.vertsG' U B F' ⊆ U := by
  intro x hx
  unfold vertsG' at hx
  rcases Finset.mem_union.mp hx with h | h
  · exact hBU h
  · obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp h
    have hT' := (G.famMem_keptComps.mp hT).1
    exact (Finset.mem_sdiff.mp (G.famOutComps_sub hT' hxT)).1

-- proof of `famRestrict_hits` by claude-haiku (fallback, compile round 1)
/-- If `X_S` meets every set of `F'`, then `S ∩ V(G')` meets every set of `Q'`.
Proof: `Q = B.filter (x_v ∈ A)` for a flag-free `A ∈ F'` (`famQp_mem`);
`h A` gives `y ∈ A ∩ X_S`; `y` is not a flag, so `y = x_v` (cases on `y`);
`famXS_x_mem` gives `v ∈ S ∩ B`, and `B ⊆ V(G')` (`subset_union_left`). -/
theorem famRestrict_hits {U B S : Finset V} {F' : Finset (Finset (FSym V E))}
    (h : Hits (G.XS U B S) F') : ∀ Q ∈ Qp B F', ∃ v ∈ Q, v ∈ S ∩ G.vertsG' U B F' := by
  unfold Hits at h
  intro Q hQ
  obtain ⟨A, hA, hfree, rfl⟩ := famQp_mem.mp hQ
  obtain ⟨y, hyA, hyX⟩ := h A hA
  cases y with
  | x v =>
    have hv := G.famXS_x_mem hyX
    refine ⟨v, Finset.mem_filter.mpr ⟨hv.2, hyA⟩, Finset.mem_inter.mpr ⟨hv.1, ?_⟩⟩
    unfold vertsG'
    exact Finset.mem_union_left _ hv.2
  | z T =>
    exact absurd (hfree (FSym.z T) hyA) (by simp [FSym.isFlag])
  | a e =>
    exact absurd (hfree (FSym.a e) hyA) (by simp [FSym.isFlag])

/-! ### `lem:family`(c) -/

-- proof of `famXl_hits` by claude-haiku (fallback, compile round 1)
/-- `Xl` meets every set of `F'` when `S'` meets every set of `Q'`.
Proof: a set `A ∈ F'` with a flag `y` is met by `y ∈ F'.biUnion flags`; a
flag-free `A` gives `Q = B.filter (x_v ∈ A) ∈ Q'` (`famQp_mem`), `hQ` gives
`v ∈ Q ∩ S'`, so `x_v ∈ A` and `x_v ∈ (S' ∩ B).image x`. -/
theorem famXl_hits {B S' : Finset V} {F' : Finset (Finset (FSym V E))}
    (hQ : ∀ Q ∈ Qp B F', ∃ v ∈ Q, v ∈ S') :
    Hits ((S' ∩ B).image FSym.x ∪ F'.biUnion (fun A => A.filter (fun y => y.isFlag))) F' := by
  unfold Hits
  intro A hA
  by_cases hfl : ∃ y ∈ A, y.isFlag = true
  · obtain ⟨y, hy, hyf⟩ := hfl
    exact ⟨y, hy, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨hy, hyf⟩⟩)⟩
  · have hfree : ∀ y ∈ A, y.isFlag = false := by
      intro y hy
      by_contra hne
      exact hfl ⟨y, hy, by simpa using hne⟩
    obtain ⟨v, hvQ, hvS⟩ := hQ _ (famQp_mem.mpr ⟨A, hA, hfree, rfl⟩)
    have hxA : FSym.x v ∈ A := (Finset.mem_filter.mp hvQ).2
    have hvB : v ∈ B := (Finset.mem_filter.mp hvQ).1
    exact ⟨FSym.x v, hxA, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨hvS, hvB⟩, rfl⟩)⟩

-- proof of `famXl_z` by claude-haiku (fallback, compile round 1)
/-- `z_T ∈ Xl` iff `z_T` occurs in `F'`. Proof: `simp [FSym.isFlag]`. -/
theorem famXl_z {B S' T : Finset V} {F' : Finset (Finset (FSym V E))} :
    FSym.z T ∈ (S' ∩ B).image FSym.x ∪ F'.biUnion (fun A => A.filter (fun y => y.isFlag)) ↔
      ∃ A ∈ F', FSym.z T ∈ A := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h1
      cases hv
    · obtain ⟨A, hA, h2⟩ := Finset.mem_biUnion.mp h1
      exact ⟨A, hA, (Finset.mem_filter.mp h2).1⟩
  · rintro ⟨A, hA, hzA⟩
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨hzA, rfl⟩⟩)

-- proof of `famXl_a` by claude-haiku (fallback, compile round 1)
/-- `a_e ∈ Xl` iff `a_e` occurs in `F'`. Proof: `simp [FSym.isFlag]`. -/
theorem famXl_a {B S' : Finset V} {F' : Finset (Finset (FSym V E))} {e : E} :
    FSym.a e ∈ (S' ∩ B).image FSym.x ∪ F'.biUnion (fun A => A.filter (fun y => y.isFlag)) ↔
      ∃ A ∈ F', FSym.a e ∈ A := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h1
      cases hv
    · obtain ⟨A, hA, h2⟩ := Finset.mem_biUnion.mp h1
      exact ⟨A, hA, (Finset.mem_filter.mp h2).1⟩
  · rintro ⟨A, hA, haA⟩
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨haA, rfl⟩⟩)

-- proof of `famXl_x` by claude-haiku (fallback, compile round 1)
/-- `x_v ∈ Xl` iff `v ∈ S' ∩ B`. Proof: `simp [FSym.isFlag]`. -/
theorem famXl_x {B S' : Finset V} {F' : Finset (Finset (FSym V E))} {v : V} :
    FSym.x v ∈ (S' ∩ B).image FSym.x ∪ F'.biUnion (fun A => A.filter (fun y => y.isFlag)) ↔
      v ∈ S' ∩ B := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h1
      rw [FSym.x.inj hwv] at hw
      exact hw
    · obtain ⟨A, _, h2⟩ := Finset.mem_biUnion.mp h1
      have h3 := (Finset.mem_filter.mp h2).2
      simp [FSym.isFlag] at h3
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, h, rfl⟩)

/-- (c): an omitted core edge has an end in `S'`. -/
theorem famLift_core {U B S' : Finset V} {F' : Finset (Finset (FSym V E))}
    (hsound : ∀ X : Finset (FSym V E), Hits X F' → Hits X (G.family U B))
    (hQ : ∀ Q ∈ Qp B F', ∃ v ∈ Q, v ∈ S') {e : E} (he : e ∈ G.edgesIn B)
    (hk : e ∉ G.keptCore B F') : ∃ v ∈ G.ends e, v ∈ S' := by
  have hX := hsound _ (famXl_hits hQ)
  have ha : FSym.a e ∉ (S' ∩ B).image FSym.x ∪ F'.biUnion (fun A => A.filter (fun y => y.isFlag)) := by
    rw [famXl_a]
    intro h
    exact hk (G.famMem_keptCore.mpr ⟨he, h⟩)
  obtain ⟨v, -, hv, hx⟩ := G.famHits_C3 hX he ha
  exact ⟨v, hv, (mem_inter.mp (famXl_x.mp hx)).1⟩

/-- (c): an omitted outside component has `α_T(S') ≤ 1`, and if
`α_T(S') ≥ 1` it is a tree. -/
theorem famLift_omit {U B S' T : Finset V} {F' : Finset (Finset (FSym V E))}
    (hsound : ∀ X : Finset (FSym V E), Hits X F' → Hits X (G.family U B))
    (hQ : ∀ Q ∈ Qp B F', ∃ v ∈ Q, v ∈ S') (hT : T ∈ G.outComps U B)
    (hk : T ∉ G.keptComps U B F') :
    G.alpha B S' T ≤ 1 ∧ (1 ≤ G.alpha B S' T → (G.edgesIn T).card + 1 ≤ T.card) := by
  have hX := hsound _ (famXl_hits hQ)
  have hz : FSym.z T ∉ (S' ∩ B).image FSym.x ∪ F'.biUnion (fun A => A.filter (fun y => y.isFlag)) := by
    rw [famXl_z]
    intro h
    exact hk (G.famMem_keptComps.mpr ⟨hT, h⟩)
  have hxS : ∀ u ∈ B \ S', FSym.x u ∉
      (S' ∩ B).image FSym.x ∪ F'.biUnion (fun A => A.filter (fun y => y.isFlag)) := by
    intro u hu hx
    exact (mem_sdiff.mp hu).2 (mem_inter.mp (famXl_x.mp hx)).1
  refine ⟨G.famAlpha_le_one hX hT hz hxS, fun h1 => ?_⟩
  have h2 := G.famAlpha_tree hX hT hz hxS h1
  rw [G.famOutComps_excess hT] at h2
  omega

theorem famEdgeV'_cases_mem {U B : Finset V} {F' : Finset (Finset (FSym V E))} {x : V}
    (hx : x ∈ G.vertsG' U B F') : x ∈ B ∨ ∃ T ∈ G.keptComps U B F', x ∈ T := by
  unfold vertsG' at hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Or.inl h
  · obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp h
    exact Or.inr ⟨T, hT, hxT⟩

-- proof of `famEdgeV'_cases` by claude-haiku (fallback, compile round 2)
/-- An edge of `G[V(G')]` is a core edge, or lies inside a kept component, or
joins a kept component to `B`.
Proof: `V(G') = B ∪ ⋃ kept`. Write `G.ends e = s(a, b)`. If `a, b ∈ B`: core.
If, say, `a ∈ T` kept: if `b ∈ B`, `e ∈ edgesBetween T B`
(`famMem_edgesBetween`); if `b ∈ T'` kept, `e ∈ G.edgesIn (U \ B)` and
`famOutComps_edge` gives `e ∈ G.edgesIn T`. Symmetric with `Sym2.eq_swap`. -/
theorem famEdgeV'_cases {U B : Finset V} {F' : Finset (Finset (FSym V E))} {e : E}
    (he : e ∈ G.edgesIn (G.vertsG' U B F')) :
    e ∈ G.edgesIn B ∨ ∃ T ∈ G.keptComps U B F', e ∈ G.edgesIn T ∨ e ∈ G.edgesBetween T B := by
  have hE := (Finset.mem_filter.mp he).2
  obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) := Sym2.exists.mp ⟨G.ends e, rfl⟩
  have haE : a ∈ G.ends e := by rw [hab]; exact Sym2.mem_mk_left _ _
  have hbE : b ∈ G.ends e := by rw [hab]; exact Sym2.mem_mk_right _ _
  rcases G.famEdgeV'_cases_mem (hE a haE) with haB | ⟨T, hT, haT⟩ <;>
    rcases G.famEdgeV'_cases_mem (hE b hbE) with hbB | ⟨T', hT', hbT'⟩
  · left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
    intro v hv
    rw [hab] at hv
    rcases Sym2.mem_iff.mp hv with h | h
    · rw [h]; exact haB
    · rw [h]; exact hbB
  · right
    refine ⟨T', hT', Or.inr (G.famMem_edgesBetween.mpr ⟨b, hbT', a, haB, ?_⟩)⟩
    rw [hab, Sym2.eq_swap]
  · right
    exact ⟨T, hT, Or.inr (G.famMem_edgesBetween.mpr ⟨a, haT, b, hbB, hab⟩)⟩
  · have hT0 := (G.famMem_keptComps.mp hT).1
    have hT0' := (G.famMem_keptComps.mp hT').1
    have hUB : e ∈ G.edgesIn (U \ B) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      intro v hv
      rw [hab] at hv
      rcases Sym2.mem_iff.mp hv with h | h
      · rw [h]; exact G.famOutComps_sub hT0 haT
      · rw [h]; exact G.famOutComps_sub hT0' hbT'
    right
    exact ⟨T, hT, Or.inl (G.famOutComps_edge hT0 hUB haE haT)⟩

-- proof of `famEdgesV'_cover` by claude-haiku (fallback, compile round 1)
/-- If every omitted core edge has an end in `S'`, every edge of `G[V(G') \ S']`
is an edge of `G'`.
Proof: `famEdgesIn_mono` into `G.edgesIn V(G')`, then `famEdgeV'_cases`; a
core edge is kept (else it has an end in `S'`, but its ends avoid `S'`), and
kept core edges and edges of kept components are in `edgesG'` by definition
(`mem_union`, `mem_biUnion`). -/
theorem famEdgesV'_cover {U B S' : Finset V} {F' : Finset (Finset (FSym V E))}
    (hcore : ∀ e ∈ G.edgesIn B, e ∉ G.keptCore B F' → ∃ v ∈ G.ends e, v ∈ S') :
    G.edgesIn (G.vertsG' U B F' \ S') ⊆ G.edgesG' U B F' := by
  intro e he
  unfold edgesG'
  have hW := G.famEdgesIn_mono (fun x hx => (Finset.mem_sdiff.mp hx).1) he
  rcases G.famEdgeV'_cases hW with hcoreE | ⟨T, hT, hTin | hTB⟩
  · by_cases hk : e ∈ G.keptCore B F'
    · exact Finset.mem_union_left _ hk
    · exfalso
      obtain ⟨v, hv, hvS⟩ := hcore e hcoreE hk
      exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp he).2 v hv)).2 hvS
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_union_left _ hTin⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_union_right _ hTB⟩)

-- proof of `famOmit_disj` by claude-haiku (fallback, compile round 1)
/-- An omitted outside component is disjoint from `V(G')`.
Proof: it misses `B` (`famOutComps_sub`) and every kept component
(`famOutComps_disj`, it is not kept). -/
theorem famOmit_disj {U B T : Finset V} {F' : Finset (Finset (FSym V E))}
    (hT : T ∈ G.outComps U B) (hk : T ∉ G.keptComps U B F') :
    Disjoint T (G.vertsG' U B F') := by
  rw [Finset.disjoint_left]
  intro x hxT hxW
  have hB : x ∉ B := (Finset.mem_sdiff.mp (G.famOutComps_sub hT hxT)).2
  unfold vertsG' at hxW
  rcases Finset.mem_union.mp hxW with hxB | h
  · exact hB hxB
  · obtain ⟨T', hT', hxT'⟩ := Finset.mem_biUnion.mp h
    have hT'0 := (G.famMem_keptComps.mp hT').1
    have hne : T ≠ T' := fun h' => hk (by rw [h']; exact hT')
    exact Finset.disjoint_left.mp (G.famOutComps_disj hT hT'0 hne) hxT hxT'

-- proof of `famU_decomp` by claude-haiku (fallback, compile round 2)
/-- `U \ S' = (V(G') \ S') ∪ ⋃ omitted components`, for `B ⊆ U`, `S' ⊆ V(G')`.
Proof: `ext x`. `⊆`: `x ∈ B` is in `V(G')`; `x ∈ U \ B` lies in its outside
component `compVerts (U \ B) x` (`famOutComps_of_mem`, `famCompVerts_self`),
kept or omitted. `⊇`: `famVerts_sub`; an omitted component is in `U` and
misses `S' ⊆ V(G')` (`famOmit_disj`). -/
theorem famU_decomp {U B S' : Finset V} {F' : Finset (Finset (FSym V E))} (hBU : B ⊆ U)
    (hS' : S' ⊆ G.vertsG' U B F') :
    U \ S' = (G.vertsG' U B F' \ S') ∪ ((G.outComps U B) \ (G.keptComps U B F')).biUnion id := by
  classical
  ext x
  constructor
  · intro hx
    have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
    have hxS : x ∉ S' := (Finset.mem_sdiff.mp hx).2
    by_cases hxB : x ∈ B
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, hxS⟩)
      unfold vertsG'
      exact Finset.mem_union_left _ hxB
    · have hxUB : x ∈ U \ B := Finset.mem_sdiff.mpr ⟨hxU, hxB⟩
      have hxT : x ∈ G.compVerts (U \ B) x := by
        unfold compVerts
        exact Finset.mem_filter.mpr ⟨hxUB, SimpleGraph.Reachable.refl x⟩
      have hTo := G.famOutComps_of_mem hxUB
      by_cases hk : G.compVerts (U \ B) x ∈ G.keptComps U B F'
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, hxS⟩)
        unfold vertsG'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hk, hxT⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hTo, hk⟩, hxT⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_sdiff.mpr ⟨G.famVerts_sub hBU F' (Finset.mem_sdiff.mp h).1,
        (Finset.mem_sdiff.mp h).2⟩
    · obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hTo, hTk⟩ := Finset.mem_sdiff.mp hT
      have hxS : x ∉ S' := fun hS =>
        Finset.disjoint_left.mp (G.famOmit_disj hTo hTk) hxT (hS' hS)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (G.famOutComps_sub hTo hxT)).1, hxS⟩

-- proof of `famStep_sub` by claude-haiku (fallback, compile round 1)
/-- The partial unions `Y = (V(G') \ S') ∪ ⋃ O'` (`O'` omitted components) lie
in `U` and miss `S'`. Proof: `famVerts_sub`, `famOutComps_sub`,
`famOmit_disj` with `S' ⊆ V(G')`. -/
theorem famStep_sub {U B S' : Finset V} {F' : Finset (Finset (FSym V E))} (hBU : B ⊆ U)
    (hS' : S' ⊆ G.vertsG' U B F') {O' : Finset (Finset V)}
    (hO' : O' ⊆ (G.outComps U B) \ (G.keptComps U B F')) :
    (G.vertsG' U B F' \ S') ∪ O'.biUnion id ⊆ U ∧
      Disjoint ((G.vertsG' U B F' \ S') ∪ O'.biUnion id) S' := by
  constructor
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact G.famVerts_sub hBU F' (Finset.mem_sdiff.mp h).1
    · obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_sdiff.mp (G.famOutComps_sub (Finset.mem_sdiff.mp (hO' hT)).1 hxT)).1
  · rw [Finset.disjoint_left]
    intro x hx hxS
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp h).2 hxS
    · obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp h
      have hTo := Finset.mem_sdiff.mp (hO' hT)
      exact Finset.disjoint_left.mp (G.famOmit_disj hTo.1 hTo.2) hxT (hS' hxS)

-- proof of `famStep_disj` by claude-haiku (fallback, compile round 1)
/-- A new omitted component `T ∉ O'` misses the partial union.
Proof: `famOmit_disj` for `V(G')`, `famOutComps_disj` for each member of
`O'` (`disjoint_biUnion_left`). -/
theorem famStep_disj {U B S' T : Finset V} {F' : Finset (Finset (FSym V E))}
    {O' : Finset (Finset V)} (hO' : O' ⊆ (G.outComps U B) \ (G.keptComps U B F'))
    (hT : T ∈ (G.outComps U B) \ (G.keptComps U B F')) (hTO : T ∉ O') :
    Disjoint ((G.vertsG' U B F' \ S') ∪ O'.biUnion id) T := by
  rw [Finset.disjoint_left]
  intro x hx hxT
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.disjoint_left.mp
      (G.famOmit_disj (Finset.mem_sdiff.mp hT).1 (Finset.mem_sdiff.mp hT).2) hxT
      (Finset.mem_sdiff.mp h).1
  · obtain ⟨T', hT', hxT'⟩ := Finset.mem_biUnion.mp h
    have hne : T ≠ T' := fun h' => hTO (by rw [h']; exact hT')
    have hTO' := Finset.mem_sdiff.mp (hO' hT')
    exact Finset.disjoint_left.mp (G.famOutComps_disj (Finset.mem_sdiff.mp hT).1 hTO'.1 hne)
      hxT hxT'

-- proof of `famCrossing_card` by claude-haiku (fallback, compile round 1)
/-- The crossing edges of `Y ⊆ U` (missing `S` and `T`) and an outside
component `T` number at most `α_T(S)`.
Proof: by `famCrossing_ends` a crossing edge is `s(y, t)` with `y ∈ Y`,
`t ∈ T`; `y ∉ U \ B` (else `famOutComps_edge` on `e ∈ G.edgesIn (U \ B)`
puts `y ∈ T`), so `y ∈ B \ S`, and `e ∈ edgesBetween {y} T`. So the crossing
set is a subset of `(B \ S).biUnion (edgesBetween {·} T)`; `famAtt_card`. -/
theorem famCrossing_card {U B S T Y : Finset V} (hT : T ∈ G.outComps U B) (hYU : Y ⊆ U)
    (hYT : Disjoint Y T) (hYS : Disjoint Y S) :
    (G.edgesIn (Y ∪ T) \ (G.edgesIn Y ∪ G.edgesIn T)).card ≤ G.alpha B S T := by
  have hatt := G.famAtt_card hT S
  rw [← hatt]
  apply Finset.card_le_card
  intro e he
  have hnot := (Finset.mem_sdiff.mp he).2
  obtain ⟨y, hy, t, ht, hyt⟩ := G.famCrossing_ends hYT he
  have hyB : y ∈ B := by
    by_contra hyB
    have hyUB : y ∈ U \ B := Finset.mem_sdiff.mpr ⟨hYU hy, hyB⟩
    have hUB : e ∈ G.edgesIn (U \ B) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      intro v hv
      rw [hyt] at hv
      rcases Sym2.mem_iff.mp hv with h | h
      · rw [h]; exact hyUB
      · rw [h]; exact G.famOutComps_sub hT ht
    have htE : t ∈ G.ends e := by rw [hyt]; exact Sym2.mem_mk_right _ _
    exact hnot (Finset.mem_union_right _ (G.famOutComps_edge hT hUB htE ht))
  have hyS : y ∉ S := Finset.disjoint_left.mp hYS hy
  exact Finset.mem_biUnion.mpr
    ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyS⟩,
      G.famMem_edgesBetween.mpr ⟨y, Finset.mem_singleton_self y, t, ht, hyt⟩⟩

/-! ### The targets -/

namespace Proved

/-- `lem:family`, form: every set of `F(G, B)` has at most three elements
and exactly one flag. -/
theorem family_form (U B : Finset V) :
    ∀ A ∈ G.family U B, A.card ≤ 3 ∧ (A.filter (fun y => y.isFlag)).card = 1 := by
  intro A hA
  rcases G.famFamily_cases hA with ⟨T, -, u, -, v, -, -, rfl⟩ | ⟨T, -, u, -, -, rfl⟩ | ⟨e, -, rfl⟩
  · exact famForm_C1 u v T
  · exact famForm_C2 u T
  · exact G.famForm_C3 B e

/-- `lem:family`(a), first sentence: for every `S`, `X_S` meets every set of
`F(G, B)`. -/
theorem family_hits (r : ℕ) (U B : Finset V) (hBU : B ⊆ U) (hB : G.InPi r (U \ B))
    (S : Finset V) :
    Hits (G.XS U B S) (G.family U B) := by
  intro A hA
  rcases G.famFamily_cases hA with ⟨T, hT, u, hu, v, hv, huv, rfl⟩ | ⟨T, hT, u, hu, hc, rfl⟩ |
      ⟨e, he, rfl⟩
  · by_cases huS : u ∈ S
    · exact ⟨FSym.x u, by simp, G.famXS_x huS (G.famNB_iff.mp hu).1⟩
    by_cases hvS : v ∈ S
    · exact ⟨FSym.x v, by simp, G.famXS_x hvS (G.famNB_iff.mp hv).1⟩
    refine ⟨FSym.z T, by simp, G.famXS_z hT ?_⟩
    by_cases hd : Disjoint T S
    · exact Or.inr (G.famActive_C1 hd hu hv huS hvS huv)
    · exact Or.inl hd
  · by_cases huS : u ∈ S
    · exact ⟨FSym.x u, by simp, G.famXS_x huS (G.famNB_iff.mp hu).1⟩
    refine ⟨FSym.z T, by simp, G.famXS_z hT ?_⟩
    by_cases hd : Disjoint T S
    · exact Or.inr (G.famActive_C2 hd hu huS hc)
    · exact Or.inl hd
  · by_cases h : ∀ v ∈ G.ends e, v ∉ S
    · exact ⟨FSym.a e, mem_insert_self _ _, G.famXS_a he h⟩
    · push Not at h
      obtain ⟨v, hv, hvS⟩ := h
      have hvB : v ∈ B := (G.inPi_zero_mono_mem_edgesIn.mp he) v hv
      exact ⟨FSym.x v, mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hvB, hv⟩)),
        G.famXS_x hvS hvB⟩

/-- `lem:family`(a), second sentence: for `r ≥ 1`, if `G - S ∈ Π_r` then
`|X_S| ≤ |S| + r |B \ S|`. -/
theorem family_card_pi (r : ℕ) (hr : 1 ≤ r) (U B : Finset V) (hBU : B ⊆ U)
    (hB : G.InPi r (U \ B)) (S : Finset V) (hS : G.InPi r (U \ S)) :
    (G.XS U B S).card ≤ S.card + r * (B \ S).card := by
  classical
  have h1 := G.famXS_card U B S
  have h2 := G.famHit_card U B S
  have h3 := card_inter_add_card_sdiff S B
  have hWsub := G.famW_sub hBU S
  have hW := G.famInPi_mono hS hWsub
  have h4 := G.famEdges_le_of_meets hr hW subset_union_left (G.famW_meets U B S)
  have h5 := G.famW_key U B S
  generalize r * (B \ S).card = m at h4 ⊢
  omega

/-- `lem:family`(a), third sentence: if `G - B` is a forest then
`|X_S| ≤ |S| + |B \ S| + ex(G - S)`. -/
theorem family_card_forest (U B : Finset V) (hBU : B ⊆ U) (hB : G.InPi 0 (U \ B))
    (S : Finset V) :
    ((G.XS U B S).card : ℤ) ≤ S.card + (B \ S).card + G.excess (U \ S) := by
  classical
  have h1 := G.famXS_card U B S
  have h2 := G.famHit_card U B S
  have h3 := card_inter_add_card_sdiff S B
  have hex := G.famExcess_mono (G.famW_sub hBU S)
  have h5 := G.famW_key U B S
  unfold excess at hex
  unfold excess
  omega

/-- `lem:family`(b), sizes of `Q'`: if every set of `F'` is a subset of a set
of `F(G, B)`, every set of `Q'` has at most two vertices (as needed by
`lem:pd-cnf`). -/
theorem family_Qp_card (U B : Finset V) (F' : Finset (Finset (FSym V E)))
    (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀) :
    ∀ Q ∈ Qp B F', Q.card ≤ 2 := by
  intro Q hQ
  obtain ⟨A, hA, hfree, rfl⟩ := famQp_mem.mp hQ
  exact (famQ_card_le B A).trans (famFlagFree_card (Proved.family_form G U B) hsub hA hfree)

/-- `lem:family`(b), count: if every set of `F'` is a subset of a set of
`F(G, B)`, the number of outside components and core edges kept in `G'`,
plus `|Q'|`, is at most `|F'|`. -/
theorem family_kept_card (r : ℕ) (U B : Finset V) (hBU : B ⊆ U) (hB : G.InPi r (U \ B))
    (F' : Finset (Finset (FSym V E))) (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀) :
    (G.keptComps U B F').card + (G.keptCore B F').card + (Qp B F').card ≤ F'.card := by
  have hform := Proved.family_form G U B
  have h1 := G.famKeptComps_card hform hsub
  have h2 := G.famKeptCore_card hform hsub
  have h3 := famQp_card_le B F'
  have h4 := G.famKept_three hform hsub
  omega

/-- `lem:family`(b), transfer: `V(G') ⊆ U`, `G' - S'` (with
`S' = S ∩ V(G')`) is a subgraph of `G - S`, so `G - S ∈ Π_r` gives
`G' - S' ∈ Π_r` and `ex(G' - S') ≤ ex(G - S)`; and if `X_S` meets every set
of `F'`, then `S'` meets every set of `Q'`. -/
theorem family_restrict (r : ℕ) (U B : Finset V) (hBU : B ⊆ U) (hB : G.InPi r (U \ B))
    (F' : Finset (Finset (FSym V E))) (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀)
    (S : Finset V) :
    G.vertsG' U B F' ⊆ U ∧
      G.vertsG' U B F' \ (S ∩ G.vertsG' U B F') ⊆ U \ S ∧
      (G.InPi r (U \ S) →
        (G.G' U B F').InPi r (G.vertsG' U B F' \ (S ∩ G.vertsG' U B F'))) ∧
      (G.G' U B F').excess (G.vertsG' U B F' \ (S ∩ G.vertsG' U B F')) ≤
        G.excess (U \ S) ∧
      (Hits (G.XS U B S) F' → ∀ Q ∈ Qp B F', ∃ v ∈ Q, v ∈ S ∩ G.vertsG' U B F') := by
  have hV := G.famVerts_sub hBU F'
  have hsubY : G.vertsG' U B F' \ (S ∩ G.vertsG' U B F') ⊆ U \ S := by
    intro x hx
    rw [mem_sdiff] at hx ⊢
    exact ⟨hV hx.1, fun hxS => hx.2 (mem_inter.mpr ⟨hxS, hx.1⟩)⟩
  refine ⟨hV, hsubY, fun hS => ?_, ?_, G.famRestrict_hits⟩
  · exact G.famInPi_emb (G.G' U B F') Subtype.val Subtype.val_injective (fun _ => rfl) hsubY hS
  · exact (G.famSub_excess_le (G.edgesG' U B F') _).trans (G.famExcess_mono hsubY)

/-- `lem:family`(c): suppose every set meeting all sets of `F'` meets all
sets of `F(G, B)`, and `S' ⊆ V(G')` meets every set of `Q'`. If
`G' - S' ∈ Π_r` then `G - S' ∈ Π_r`. -/
theorem family_lift_pi (r : ℕ) (U B : Finset V) (hBU : B ⊆ U) (hB : G.InPi r (U \ B))
    (F' : Finset (Finset (FSym V E))) (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀)
    (hsound : ∀ X : Finset (FSym V E), Hits X F' → Hits X (G.family U B))
    (S' : Finset V) (hS' : S' ⊆ G.vertsG' U B F') (hQ : ∀ Q ∈ Qp B F', ∃ v ∈ Q, v ∈ S')
    (hpi : (G.G' U B F').InPi r (G.vertsG' U B F' \ S')) :
    G.InPi r (U \ S') := by
  have hcov := G.famEdgesV'_cover (U := U) (fun e he hk => G.famLift_core hsound hQ he hk)
  have hY0 : G.InPi r (G.vertsG' U B F' \ S') := G.famSub_inPi (G.edgesG' U B F') _ hcov hpi
  rw [G.famU_decomp hBU hS']
  apply famGlueInduct _ _ (fun Y => G.InPi r Y) hY0
  intro T hT O' hO' hTO ih
  have hT' := mem_sdiff.mp hT
  obtain ⟨hYU, hYS⟩ := G.famStep_sub hBU hS' hO'
  have hdisj := G.famStep_disj (S' := S') hO' hT hTO
  have hcr := G.famCrossing_card hT'.1 hYU hdisj hYS
  obtain ⟨hal, htr⟩ := G.famLift_omit hsound hQ hT'.1 hT'.2
  by_cases h1 : 1 ≤ G.alpha B S' T
  · exact G.famInPi_glue_tree hdisj (G.famOutComps_conn hT'.1) (htr h1) (by omega) ih
  · have h0 : G.edgesIn ((G.vertsG' U B F' \ S') ∪ O'.biUnion id ∪ T) \
        (G.edgesIn ((G.vertsG' U B F' \ S') ∪ O'.biUnion id) ∪ G.edgesIn T) = ∅ := by
      rw [← card_eq_zero]
      omega
    refine G.famInPi_glue0 hdisj ?_ ih (G.famOutComps_inPi hB hT'.1)
    rw [← sdiff_eq_empty_iff_subset]
    exact h0

/-- `lem:family`(c), forest case: under the same hypotheses, if `G - B` is a
forest then `ex(G - S') = ex(G' - S')`. -/
theorem family_lift_excess (U B : Finset V) (hBU : B ⊆ U) (hB : G.InPi 0 (U \ B))
    (F' : Finset (Finset (FSym V E))) (hsub : ∀ A ∈ F', ∃ A₀ ∈ G.family U B, A ⊆ A₀)
    (hsound : ∀ X : Finset (FSym V E), Hits X F' → Hits X (G.family U B))
    (S' : Finset V) (hS' : S' ⊆ G.vertsG' U B F') (hQ : ∀ Q ∈ Qp B F', ∃ v ∈ Q, v ∈ S') :
    G.excess (U \ S') = (G.G' U B F').excess (G.vertsG' U B F' \ S') := by
  have hcov := G.famEdgesV'_cover (U := U) (fun e he hk => G.famLift_core hsound hQ he hk)
  have heq : (G.G' U B F').excess (G.vertsG' U B F' \ S') = G.excess (G.vertsG' U B F' \ S') :=
    G.famSub_excess_eq (G.edgesG' U B F') _ hcov
  rw [heq]
  apply le_antisymm
  · rw [G.famU_decomp hBU hS']
    apply famGlueInduct _ _ (fun Y => G.excess Y ≤ G.excess (G.vertsG' U B F' \ S')) le_rfl
    intro T hT O' hO' hTO ih
    have hT' := mem_sdiff.mp hT
    obtain ⟨hYU, hYS⟩ := G.famStep_sub hBU hS' hO'
    have hdisj := G.famStep_disj (S' := S') hO' hT hTO
    have hcr := G.famCrossing_card hT'.1 hYU hdisj hYS
    have hal := (G.famLift_omit hsound hQ hT'.1 hT'.2).1
    have htree := G.famOutComps_bound hB hT'.1
    exact (G.famExcess_glue_le hdisj (G.famOutComps_nonempty hT'.1) (G.famOutComps_conn hT'.1)
      (by omega) (by omega)).trans ih
  · exact G.famExcess_mono (sdiff_subset_sdiff (G.famVerts_sub hBU F') (subset_refl _))

end Proved

end MGraph

end SubexpDeletion
