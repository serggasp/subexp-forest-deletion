module

public import SubexpDeletion.Proofs.ShorteningHelpers

@[expose] public section

/-!
# `lem:shortening`: main argument and targets

The targets of `SubexpDeletion.Shortening` are restated in
`SubexpDeletion.ShortState.Proved` and assembled from the helpers below and in
`SubexpDeletion.Proofs.ShorteningHelpers`.

Structure: every statement (a)–(c) is proved for one rule application
(`short_step_*`, split by rule as `short_r1_*`, `short_r2_*`, `short_r3_*`) and then
for `ReflTransGen` by induction (`short_multi_*`). Statement (d) is the counting
argument `short_size_*`.

Notation in docstrings: `att(s, x) = |E_s(outComp B x, B)|`; `Sub t s Y` as in the
helpers file.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

namespace ShortState

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-! ### Basic facts about one step -/

/-- Set identity for (R1)/(R2): `(s.delVerts D).verts = s.verts \ D`. -/
theorem short_delVerts_verts (s : ShortState V E) (D : Finset V) :
    (s.delVerts D).verts = s.verts \ D := rfl

/-- Set identity for (R3): `(s.contract u v e).verts = s.verts.erase v`. -/
theorem short_contract_verts (s : ShortState V E) (u v : V) (e : E) :
    (s.contract u v e).verts = s.verts.erase v := rfl

-- proof of `short_contract_sdiff` by claude-haiku (fallback, compile round 2)
/-- `(s.contract u v e).verts \ B = (s.verts \ B).erase v`.
Proof idea: `ext x; simp [contract]; tauto`. -/
theorem short_contract_sdiff (s : ShortState V E) (u v : V) (e : E) (B : Finset V) :
    (s.contract u v e).verts \ B = (s.verts \ B).erase v := by
  ext x
  simp only [ShortState.contract, Finset.mem_sdiff, Finset.mem_erase]
  tauto

/-- One step keeps the state well formed. -/
theorem short_step_wf {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t)
    (hs : s.WF) : t.WF := by
  cases h with
  | r1 v hv hvB hdeg => exact short_delVerts_wf s _ hs
  | r2 v hv hatt => exact short_delVerts_wf s _ hs
  | r3 u v e hu hv huv => exact short_contract_wf s u v e hs (mem_sdiff.mp hu).1 huv

-- proof of `short_step_subset` by claude-haiku (fallback, compile round 3)
/-- One step keeps `B` live.
Proof idea: (R1)/(R3) delete a vertex `v ∉ B`; (R2) deletes `outComp B v ⊆ s.verts \ B`
(`short_outComp_subset`). Unfold `delVerts`/`contract`; `Finset.mem_sdiff`,
`Finset.mem_erase`. -/
theorem short_step_subset {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t)
    (hB : B ⊆ s.verts) : B ⊆ t.verts := by
  cases h with
  | r1 v hv hvB hdeg =>
    intro x hx
    show x ∈ s.verts \ {v}
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hB hx, fun h' => hvB (h' ▸ hx)⟩
  | r2 v hv hatt =>
    intro x hx
    show x ∈ s.verts \ s.outComp B v
    rw [Finset.mem_sdiff]
    refine ⟨hB hx, fun hc => ?_⟩
    exact (Finset.mem_sdiff.mp (short_outComp_subset s B v hc)).2 hx
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    intro x hx
    show x ∈ s.verts.erase v
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    exact Finset.mem_erase.mpr ⟨fun h' => hvB (h' ▸ hx), hB hx⟩

-- proof of `short_step_verts_subset` by claude-haiku (fallback, compile round 2)
/-- One step only removes vertices.
Proof idea: cases; `Finset.sdiff_subset`, `Finset.erase_subset`. -/
theorem short_step_verts_subset {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t) :
    t.verts ⊆ s.verts := by
  cases h with
  | r1 v hv hvB hdeg =>
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  | r2 v hv hatt =>
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    intro x hx
    exact (Finset.mem_erase.mp hx).2

-- proof of `short_step_card_lt` by claude-haiku (fallback, compile round 2)
/-- One step removes at least one vertex.
Proof idea: cases; (R1) removes `v ∈ s.verts`, (R2) removes `outComp B v ∋ v`
(`short_mem_outComp_self`), (R3) removes `v ∈ s.verts`. Use `Finset.card_lt_card` with
`Finset.ssubset_iff_of_subset` and `short_step_verts_subset`. -/
theorem short_step_card_lt {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t) :
    t.verts.card < s.verts.card := by
  have hsub := short_step_verts_subset h
  cases h with
  | r1 v hv hvB hdeg =>
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨v, hv, fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self v)⟩)
  | r2 v hv hatt =>
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨v, (Finset.mem_sdiff.mp hv).1, fun hm => (Finset.mem_sdiff.mp hm).2 (short_mem_outComp_self s B hv)⟩)
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨v, (Finset.mem_sdiff.mp hv).1, fun hm => (Finset.mem_erase.mp hm).1 rfl⟩)

/-- Many steps only remove vertices. -/
theorem short_multi_verts_subset (B : Finset V) {s t : ShortState V E}
    (h : Relation.ReflTransGen (ShortStep B) s t) : t.verts ⊆ s.verts := by
  induction h with
  | refl => exact subset_refl _
  | tail _ hstep ih => exact (short_step_verts_subset hstep).trans ih

/-! ### (a), first part: `Ĥ - B ∈ Π_r` -/

-- proof of `short_delVerts_pi` by claude-haiku (fallback, compile round 2)
/-- Deleting vertices keeps `s - B ∈ Π_r`.
Proof idea: `(s.delVerts D).verts \ B ⊆ s.verts \ B`; `short_inPi_sub` with
`short_delVerts_sub_t`. -/
theorem short_delVerts_pi (r : ℕ) (s : ShortState V E) (B D : Finset V)
    (hpi : s.toM.InPi r (s.verts \ B)) :
    (s.delVerts D).toM.InPi r ((s.delVerts D).verts \ B) := by
  have hYX : ((s.delVerts D).verts \ B) ⊆ s.verts \ B := by
    intro x hx
    have hx1 : x ∈ (s.delVerts D).verts := (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx1).1, (Finset.mem_sdiff.mp hx).2⟩
  exact short_inPi_sub r s (s.delVerts D) hYX (short_delVerts_sub_t s D _) hpi

-- proof of `short_step_pi` by claude-haiku (fallback, compile round 2)
/-- One step keeps `s - B ∈ Π_r`.
Proof idea: (R1), (R2): `short_delVerts_pi`. (R3): rewrite with `short_contract_sdiff` and
apply `short_contract_inPi` with `X = s.verts \ B` (`u, v ∈ X`). -/
theorem short_step_pi (r : ℕ) {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t)
    (hpi : s.toM.InPi r (s.verts \ B)) : t.toM.InPi r (t.verts \ B) := by
  cases h with
  | r1 v hv hvB hdeg =>
    exact short_delVerts_pi r s B {v} hpi
  | r2 v hv hatt =>
    exact short_delVerts_pi r s B (s.outComp B v) hpi
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    rw [short_contract_sdiff]
    exact (short_contract_inPi r s huv he hends hu hv).mpr hpi

/-- The invariant `WF ∧ B ⊆ verts ∧ verts \ B ∈ Π_r` is kept along many steps. -/
theorem short_multi_inv (r : ℕ) (B : Finset V) {s t : ShortState V E}
    (h : Relation.ReflTransGen (ShortStep B) s t) (hwf : s.WF) (hB : B ⊆ s.verts)
    (hpi : s.toM.InPi r (s.verts \ B)) :
    t.WF ∧ B ⊆ t.verts ∧ t.toM.InPi r (t.verts \ B) := by
  induction h with
  | refl => exact ⟨hwf, hB, hpi⟩
  | tail _ hstep ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨short_step_wf hstep h1, short_step_subset hstep h2, short_step_pi r hstep h3⟩

/-! ### (a), second part: attachment edges -/

-- proof of `short_att_le` by claude-opus (fallback, compile round 2)
/-- Comparison of attachment edges: if the outside component of `x` in `t` lies in that of
`s`, and attachment edges of `t` are live edges of `s` with the same ends, then
`att(t, x) ≤ att(s, x)`.
Proof idea: `short_card_edgesBetween` on both sides, then `Finset.card_le_card` of the
filters (an edge of the `t`-filter has ends `s(a, b)`, `a ∈ t.outComp`, `b ∈ B`; `h2`
puts it in `s.edges` with ends `s(a, b)`, `a ∈ s.outComp` by `h1`). -/
theorem short_att_le (B : Finset V) (s t : ShortState V E) (x : V)
    (h1 : t.outComp B x ⊆ s.outComp B x)
    (h2 : ∀ e ∈ t.edges, ∀ a ∈ t.outComp B x, ∀ b ∈ B, t.ends e = s(a, b) →
      e ∈ s.edges ∧ s.ends e = s(a, b)) :
    (t.toM.edgesBetween (t.outComp B x) B).card ≤
      (s.toM.edgesBetween (s.outComp B x) B).card := by
  rw [short_card_edgesBetween, short_card_edgesBetween]
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  obtain ⟨het, a, ha, b, hb, hends⟩ := he
  obtain ⟨hes, hse⟩ := h2 e het a ha b hb hends
  exact ⟨hes, a, h1 ha, b, hb, hse⟩

-- proof of `short_delVerts_att` by claude-haiku (fallback, compile round 1)
/-- Deleting vertices does not increase attachments.
Proof idea: `short_att_le`; `h1` from `short_compVerts_sub` (unfold `outComp`;
`(s.delVerts D).verts \ B ⊆ s.verts \ B`, `short_delVerts_sub_t`); `h2` from
`short_delVerts_sub_t` (the ends are unchanged). -/
theorem short_delVerts_att (B D : Finset V) (s : ShortState V E) (x : V) :
    ((s.delVerts D).toM.edgesBetween ((s.delVerts D).outComp B x) B).card ≤
      (s.toM.edgesBetween (s.outComp B x) B).card := by
  apply short_att_le B s (s.delVerts D) x
  · unfold outComp
    refine short_compVerts_sub s (s.delVerts D) (X := s.verts \ B)
      (Y := (s.delVerts D).verts \ B) ?_ (short_delVerts_sub_t s D _) x
    intro y hy
    simp only [delVerts, Finset.mem_sdiff] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  · exact fun e he a _ b _ hab => ⟨(Finset.mem_filter.mp he).1, hab⟩

-- proof of `short_contract_att` by claude-opus (fallback, compile round 3)
/-- (R3) does not increase attachments of a component of a surviving outside vertex.
Proof idea: `short_att_le`. `h1`: unfold `outComp`, rewrite with `short_contract_sdiff` and
`short_contract_compVerts` (with `X = s.verts \ B`, `x ∈ X.erase v`); `Finset.erase_subset`.
`h2`: an edge `e' ∈ s.edges.erase e` with `Sym2.map f (s.ends e') = s(a, b)`,
`f y = if y = v then u else y`; write `s.ends e' = s(a', b')`. Since `b ∈ B` and `u ∉ B`,
the preimage of `b` is `b` itself; the preimage of `a` is `a` or `v` (if `a = u`); in the
latter case `s.ends e' = s(v, b)`, contradicting `hnv b hb` (`Adj`). So
`s.ends e' = s(a, b)` (possibly after `Sym2.eq_swap`). -/
theorem short_contract_att (B : Finset V) (s : ShortState V E) {u v : V} {e : E}
    (hu : u ∈ s.verts \ B) (hv : v ∈ s.verts \ B) (huv : u ≠ v)
    (hnv : ∀ b ∈ B, ¬ s.Adj v b) (he : e ∈ s.edges) (hends : s.ends e = s(u, v))
    (x : V) (hx : x ∈ (s.contract u v e).verts \ B) :
    ((s.contract u v e).toM.edgesBetween ((s.contract u v e).outComp B x) B).card ≤
      (s.toM.edgesBetween (s.outComp B x) B).card := by
  apply short_att_le B s (s.contract u v e) x
  · unfold outComp
    have hx' : x ∈ (s.verts \ B).erase v := by rwa [short_contract_sdiff] at hx
    rw [short_contract_sdiff, short_contract_compVerts s huv he hends hu hv hx']
    exact Finset.erase_subset _ _
  · intro e' he' a _ b hb hab
    have he's : e' ∈ s.edges := (Finset.mem_erase.mp he').2
    refine ⟨he's, ?_⟩
    have hbu : b ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hb)
    have hab' : Sym2.map (fun y => if y = v then u else y) (s.ends e') = s(a, b) := hab
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (s.ends e')
    have hpq' : s.ends e' = s(p, q) := hpq.symm
    rw [hpq', Sym2.map_mk] at hab'
    rw [hpq']
    by_cases hp : p = v
    · exfalso
      rw [if_pos hp] at hab'
      rcases Sym2.eq_iff.mp hab' with ⟨_, h⟩ | ⟨h, _⟩
      · by_cases hq : q = v
        · rw [if_pos hq] at h
          exact hbu h.symm
        · rw [if_neg hq] at h
          exact hnv b hb ⟨e', he's, by rw [hpq', hp, h]⟩
      · exact hbu h.symm
    · rw [if_neg hp] at hab'
      by_cases hq : q = v
      · exfalso
        rw [if_pos hq] at hab'
        rcases Sym2.eq_iff.mp hab' with ⟨_, h⟩ | ⟨h, _⟩
        · exact hbu h.symm
        · exact hnv b hb ⟨e', he's, by rw [hpq', hq, h, Sym2.eq_swap]⟩
      · rwa [if_neg hq] at hab'

/-- One step does not increase the attachments of the outside component of a surviving
vertex. Proof idea: cases; `short_delVerts_att`, `short_contract_att`. -/
theorem short_step_att {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t) :
    ∀ x ∈ t.verts \ B, (t.toM.edgesBetween (t.outComp B x) B).card ≤
      (s.toM.edgesBetween (s.outComp B x) B).card := by
  intro x hx
  cases h with
  | r1 v hv hvB hdeg => exact short_delVerts_att B _ s x
  | r2 v hv hatt => exact short_delVerts_att B _ s x
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    exact short_contract_att B s hu hv huv hnv he hends x hx

/-- Many steps do not increase attachments. -/
theorem short_multi_att (B : Finset V) {s t : ShortState V E}
    (h : Relation.ReflTransGen (ShortStep B) s t) :
    ∀ x ∈ t.verts \ B, (t.toM.edgesBetween (t.outComp B x) B).card ≤
      (s.toM.edgesBetween (s.outComp B x) B).card := by
  induction h with
  | refl => intro x _; exact le_rfl
  | tail hrest hstep ih =>
    intro x hx
    have hx' : x ∈ _ \ B := mem_sdiff.mpr
      ⟨short_step_verts_subset hstep (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (short_step_att hstep x hx).trans (ih x hx')

/-! ### (R2): the deleted component -/

-- proof of `short_r2_noCross` by claude-haiku (fallback, compile round 3)
/-- No live edge joins the deleted component `T = outComp B v` (without attachments) to
another live vertex.
Proof idea: let `x ∈ s.verts \ T`, `y ∈ T` be ends of a live edge `e`; `x ≠ y`, so
`s.ends e = s(x, y)` (`Sym2.mem_and_mem_iff`). If `x ∈ B`, `e` is an attachment edge
(`short_card_edgesBetween` / membership in `edgesBetween`, ends `s(y, x)`), contradicting
`hatt`. Otherwise `x ∈ s.verts \ B` is adjacent to `y` in `s.toM.adjGraph (s.verts \ B)`
(`short_adj_iff`), so `x ∈ T` (`short_compVerts_closed`); contradiction. -/
theorem short_r2_noCross (B : Finset V) (s : ShortState V E) (v : V)
    (hatt : s.toM.edgesBetween (s.outComp B v) B = ∅) :
    ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e,
      x ∈ s.verts \ s.outComp B v → y ∉ s.outComp B v := by
  intro e he x hx y hy hxT hyT
  have hne : x ≠ y := fun h => (Finset.mem_sdiff.mp hxT).2 (by rw [h]; exact hyT)
  have hz : s.ends e = s(x, y) := (Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩
  have hyC := hyT
  by_cases hxB : x ∈ B
  · have hmem : (⟨e, he⟩ : {e // e ∈ s.edges}) ∈ s.toM.edgesBetween (s.outComp B v) B := by
      unfold MGraph.edgesBetween
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyT, x, hxB, ?_⟩
      show s.ends e = s(y, x)
      rw [hz, Sym2.eq_swap]
    rw [hatt] at hmem
    simp at hmem
  · have hxX : x ∈ s.verts \ B := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxT).1, hxB⟩
    have hyX : y ∈ s.verts \ B := ((MGraph.inPi_zero_mono_mem_compVerts s.toM).mp hyT).1
    have hyx : y ≠ x := hne.symm
    have hadj : (s.toM.adjGraph (s.verts \ B)).Adj y x :=
      (short_adj_iff s (s.verts \ B) y x).mpr ⟨hyX, hxX, hyx, e, he, by rw [hz, Sym2.eq_swap]⟩
    have hxC := short_compVerts_closed s.toM (X := s.verts \ B) (v := v) hyT hadj
    exact (Finset.mem_sdiff.mp hxT).2 hxC

-- proof of `short_r2_split` by claude-haiku (fallback, compile round 1)
/-- `s.verts \ S` splits into the surviving part and the deleted part of the component.
Proof idea: `ext x; simp [delVerts]`; uses `T ⊆ s.verts`; `tauto`. -/
theorem short_r2_split (s : ShortState V E) (T S : Finset V) (hT : T ⊆ s.verts) :
    s.verts \ S = ((s.delVerts T).verts \ S) ∪ (T \ S) := by
  ext x
  simp only [ShortState.delVerts, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro h
    by_cases hT' : x ∈ T
    · exact Or.inr ⟨hT', h.2⟩
    · exact Or.inl ⟨⟨h.1, hT'⟩, h.2⟩
  · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨hT h1, h2⟩

-- proof of `short_r2_tree_excess` by claude-haiku (fallback, compile round 2)
/-- In a forest, the deleted component is a tree: excess `0`.
Proof idea: let `T = outComp B v = compVerts (s.verts \ B) v`. Unfold `MGraph.excess`:
`numComp T = 1` (`short_numComp_comp`), `|E(T)| = |compEdges (s.verts \ B) v|`
(`short_compEdges_eq`), and `hforest v hv` gives `|E(T)| + 1 ≤ |T|`; so `excess T ≤ 0`,
and `MGraph.excess_nonneg` gives `≥ 0`. -/
theorem short_r2_tree_excess (B : Finset V) (s : ShortState V E) {v : V}
    (hv : v ∈ s.verts \ B) (hforest : s.toM.InPi 0 (s.verts \ B)) :
    s.toM.excess (s.outComp B v) = 0 := by
  have hcomp : s.toM.numComp (s.outComp B v) = 1 := short_numComp_comp s.toM hv
  have hedges : (s.toM.edgesIn (s.outComp B v)).card =
      (s.toM.compEdges (s.verts \ B) v).card := by
    rw [short_compEdges_eq]
    rfl
  have hpi : (s.toM.compEdges (s.verts \ B) v).card + 1 ≤ (s.outComp B v).card + 0 :=
    hforest v hv
  have hnn := MGraph.excess_nonneg s.toM (s.outComp B v)
  unfold MGraph.excess at hnn ⊢
  omega

/-! ### (b), first sentence: lifting `Π_r` -/

-- proof of `short_r1_lift_pi` by claude-haiku (fallback, compile round 2)
/-- (R1) lift of `Π_r`.
Proof idea: let `t = s.delVerts {v}`. If `v ∈ S`: `s.verts \ S = t.verts \ S` (ext, simp),
and `short_inPi_sub` with `short_delVerts_sub_s` (an end in `t.verts \ S` is not `v`).
If `v ∉ S`: `s.verts \ S = insert v (t.verts \ S)`, `short_pendant_deg1` (`v ∉ t.verts \ S`)
reduces to `s.toM.InPi r (t.verts \ S)`, which follows from `h` by `short_inPi_sub` with
`short_delVerts_sub_s`. -/
theorem short_r1_lift_pi (r : ℕ) (s : ShortState V E) {v : V} (hv : v ∈ s.verts)
    (hdeg : s.deg v ≤ 1) (S : Finset V)
    (h : (s.delVerts {v}).toM.InPi r ((s.delVerts {v}).verts \ S)) :
    s.toM.InPi r (s.verts \ S) := by
  have hY : ∀ y ∈ (s.delVerts {v}).verts \ S, y ∉ ({v} : Finset V) := by
    intro y hy hyv
    have h1 : y ∈ s.verts \ {v} := (mem_sdiff.mp hy).1
    exact (mem_sdiff.mp h1).2 hyv
  have key : s.toM.InPi r ((s.delVerts {v}).verts \ S) :=
    short_inPi_sub r (s.delVerts {v}) s (fun _ hx => hx) (short_delVerts_sub_s s {v} _ hY) h
  by_cases hvS : v ∈ S
  · have heq : s.verts \ S = (s.delVerts {v}).verts \ S := by
      ext x
      by_cases hxv : x = v
      · simp [mem_sdiff, delVerts, hxv, hvS]
      · simp [mem_sdiff, delVerts, hxv]
    rw [heq]
    exact key
  · have hvX : v ∉ (s.delVerts {v}).verts \ S := by
      intro hmem
      have h1 : v ∈ s.verts \ {v} := (mem_sdiff.mp hmem).1
      exact (mem_sdiff.mp h1).2 (mem_singleton_self v)
    have heq : s.verts \ S = insert v ((s.delVerts {v}).verts \ S) := by
      ext x
      by_cases hxv : x = v
      · simp [mem_sdiff, mem_insert, delVerts, hxv, hv, hvS]
      · simp [mem_sdiff, mem_insert, delVerts, hxv]
    rw [heq]
    exact (short_pendant_deg1 r s hvX hdeg).1.mpr key

-- proof of `short_r2_lift_pi` by claude-haiku (fallback, compile round 2)
/-- (R2) lift of `Π_r`.
Proof idea: `T = outComp B v`, `t = s.delVerts T`. Rewrite with `short_r2_split`
(`T ⊆ s.verts` by `short_outComp_subset`). `short_union_inPi` with `X = t.verts \ S`,
`Y = T \ S`: no crossing edges by `short_r2_noCross`; `s.toM.InPi r X` from `h` via
`short_inPi_sub` with `short_delVerts_sub_s` (ends in `X` avoid `T`); `s.toM.InPi r Y`
from `hpi` via `short_inPi_sub r s s` (`T \ S ⊆ s.verts \ B`). -/
theorem short_r2_lift_pi (r : ℕ) (B : Finset V) (s : ShortState V E) {v : V}
    (hatt : s.toM.edgesBetween (s.outComp B v) B = ∅) (hpi : s.toM.InPi r (s.verts \ B))
    (S : Finset V)
    (h : (s.delVerts (s.outComp B v)).toM.InPi r ((s.delVerts (s.outComp B v)).verts \ S)) :
    s.toM.InPi r (s.verts \ S) := by
  have hT : s.outComp B v ⊆ s.verts := fun x hx => (mem_sdiff.mp (short_outComp_subset s B v hx)).1
  have hY0 : ∀ y ∈ (s.delVerts (s.outComp B v)).verts \ S, y ∉ s.outComp B v := by
    intro y hy hyT
    have h1 : y ∈ s.verts \ s.outComp B v := (mem_sdiff.mp hy).1
    exact (mem_sdiff.mp h1).2 hyT
  have hX : s.toM.InPi r ((s.delVerts (s.outComp B v)).verts \ S) :=
    short_inPi_sub r (s.delVerts (s.outComp B v)) s (fun _ hx => hx)
      (short_delVerts_sub_s s (s.outComp B v) _ hY0) h
  have hTS : s.toM.InPi r (s.outComp B v \ S) :=
    short_inPi_sub r s s (fun x hx => short_outComp_subset s B v (mem_sdiff.mp hx).1)
      (fun e he _ => ⟨he, rfl⟩) hpi
  have hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e,
      x ∈ (s.delVerts (s.outComp B v)).verts \ S → y ∉ s.outComp B v \ S := by
    intro e he x hx y hy hxX hyY
    have hxT : x ∈ s.verts \ s.outComp B v := (mem_sdiff.mp hxX).1
    exact (short_r2_noCross B s v hatt e he x hx y hy hxT) (mem_sdiff.mp hyY).1
  rw [short_r2_split s (s.outComp B v) S hT]
  exact short_union_inPi r s hno hX hTS

-- proof of `short_r3_lift_pi` by claude-haiku (fallback, compile round 1)
/-- (R3) lift of `Π_r`.
Proof idea: `t = s.contract u v e`, `t.verts = s.verts.erase v`.
* `v ∈ S`: `s.verts \ S = t.verts \ S`; `short_inPi_sub r t s` with `short_contract_sub_s`.
* `v ∉ S`, `u ∉ S`: `t.verts \ S = (s.verts \ S).erase v`; `short_contract_inPi` with
  `X = s.verts \ S`.
* `v ∉ S`, `u ∈ S`: `s.verts \ S = insert v (t.verts \ S)`; `short_pendant_deg2` at `v`
  with the edge `e` (its end `u ∈ S` is outside `insert v (t.verts \ S)`); then
  `short_transfer_inPi` with `short_contract_sub_t`/`short_contract_sub_s`
  (`u, v ∉ t.verts \ S`). -/
theorem short_r3_lift_pi (r : ℕ) (s : ShortState V E) {u v : V} {e : E}
    (hu : u ∈ s.verts) (hv : v ∈ s.verts) (huv : u ≠ v) (hdv : s.deg v = 2)
    (hlv : ¬ s.HasLoop v) (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) (S : Finset V)
    (h : (s.contract u v e).toM.InPi r ((s.contract u v e).verts \ S)) :
    s.toM.InPi r (s.verts \ S) := by
  by_cases hvS : v ∈ S
  · have hvY : v ∉ s.verts \ S := fun hm => (mem_sdiff.mp hm).2 hvS
    have hsub : s.verts \ S ⊆ (s.contract u v e).verts \ S := by
      intro y hy
      rw [short_contract_sdiff]
      exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hy).2 (by rw [h]; exact hvS), hy⟩
    exact short_inPi_sub r (s.contract u v e) s hsub (short_contract_sub_s s hends hvY) h
  · by_cases huS : u ∈ S
    · have hvS' : v ∈ s.verts \ S := mem_sdiff.mpr ⟨hv, hvS⟩
      have hvY : v ∉ (s.contract u v e).verts \ S := by
        rw [short_contract_sdiff]
        exact fun hm => (mem_erase.mp hm).1 rfl
      have hX : s.toM.InPi r ((s.contract u v e).verts \ S) :=
        short_inPi_sub r (s.contract u v e) s (subset_refl _)
          (short_contract_sub_s s hends hvY) h
      have heqC : s.verts \ S = insert v ((s.contract u v e).verts \ S) := by
        rw [short_contract_sdiff]
        exact (insert_erase hvS').symm
      have hwe : v ∈ s.ends e := by
        rw [hends]
        exact Sym2.mem_mk_right u v
      have hout : ¬ ∀ y ∈ s.ends e, y ∈ insert v ((s.contract u v e).verts \ S) := by
        intro hall
        have hu2 := hall u (by rw [hends]; exact Sym2.mem_mk_left u v)
        rcases mem_insert.mp hu2 with h1 | h1
        · exact huv h1
        · exact (mem_sdiff.mp h1).2 huS
      rw [heqC]
      exact ((short_pendant_deg2 r s hvY hlv hdv he hwe hout).1).mpr hX
    · have hu' : u ∈ s.verts \ S := mem_sdiff.mpr ⟨hu, huS⟩
      have hv' : v ∈ s.verts \ S := mem_sdiff.mpr ⟨hv, hvS⟩
      rw [short_contract_sdiff] at h
      exact (short_contract_inPi r s huv he hends hu' hv').mp h

/-- One step lifts `Π_r` back. Proof idea: cases; `short_r1_lift_pi`, `short_r2_lift_pi`,
`short_r3_lift_pi`. -/
theorem short_step_lift_pi (r : ℕ) {B : Finset V} {s t : ShortState V E}
    (hstep : ShortStep B s t) (hpi : s.toM.InPi r (s.verts \ B)) (S : Finset V)
    (h : t.toM.InPi r (t.verts \ S)) : s.toM.InPi r (s.verts \ S) := by
  cases hstep with
  | r1 v hv hvB hdeg => exact short_r1_lift_pi r s hv hdeg S h
  | r2 v hv hatt => exact short_r2_lift_pi r B s hatt hpi S h
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    exact short_r3_lift_pi r s (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 huv hdv hlv he hends S h

/-- Many steps lift `Π_r` back. -/
theorem short_multi_lift_pi (r : ℕ) (B : Finset V) {s t : ShortState V E}
    (hst : Relation.ReflTransGen (ShortStep B) s t) :
    s.WF → B ⊆ s.verts → s.toM.InPi r (s.verts \ B) → ∀ S : Finset V,
      t.toM.InPi r (t.verts \ S) → s.toM.InPi r (s.verts \ S) := by
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ S h; exact h
  | head hstep hrest ih =>
    intro hwf hB hpi S h
    exact short_step_lift_pi r hstep hpi S
      (ih (short_step_wf hstep hwf) (short_step_subset hstep hB) (short_step_pi r hstep hpi) S h)

/-! ### (b), second sentence: lifting the excess (forest case) -/

-- proof of `short_r1_lift_excess` by claude-haiku (fallback, compile round 1)
/-- (R1) excess.
Proof idea: `v ∉ S` (as `S ⊆ t.verts`), `s.verts \ S = insert v (t.verts \ S)`;
`short_pendant_deg1` and `short_transfer_excess` with `short_delVerts_sub_t`,
`short_delVerts_sub_s`. -/
theorem short_r1_lift_excess (s : ShortState V E) {v : V} (hv : v ∈ s.verts)
    (hdeg : s.deg v ≤ 1) (S : Finset V) (hS : S ⊆ (s.delVerts {v}).verts) :
    s.toM.excess (s.verts \ S) = (s.delVerts {v}).toM.excess ((s.delVerts {v}).verts \ S) := by
  have hvS : v ∉ S := fun h => (mem_sdiff.mp (show v ∈ s.verts \ {v} from hS h)).2 (mem_singleton_self v)
  have hvX : v ∉ (s.delVerts {v}).verts \ S := fun hm =>
    (mem_sdiff.mp (show v ∈ s.verts \ {v} from (mem_sdiff.mp hm).1)).2 (mem_singleton_self v)
  have hY0 : ∀ y ∈ (s.delVerts {v}).verts \ S, y ∉ ({v} : Finset V) := by
    intro y hy hyv
    exact (mem_sdiff.mp (show y ∈ s.verts \ {v} from (mem_sdiff.mp hy).1)).2 hyv
  have hX : (s.delVerts {v}).toM.excess ((s.delVerts {v}).verts \ S) =
      s.toM.excess ((s.delVerts {v}).verts \ S) :=
    short_transfer_excess s (s.delVerts {v}) (short_delVerts_sub_t s {v} _)
      (short_delVerts_sub_s s {v} _ hY0)
  have heq : s.verts \ S = insert v ((s.delVerts {v}).verts \ S) := by
    ext x
    by_cases hxv : x = v
    · simp [mem_sdiff, mem_insert, delVerts, hxv, hv, hvS]
    · simp [mem_sdiff, mem_insert, delVerts, hxv]
  rw [heq, (short_pendant_deg1 0 s hvX hdeg).2]
  exact hX.symm

-- proof of `short_r2_lift_excess` by claude-haiku (fallback, compile round 1)
/-- (R2) excess, forest case.
Proof idea: `S ∩ T = ∅`, so `s.verts \ S = (t.verts \ S) ∪ T` (`short_r2_split`,
`T \ S = T`); `short_union_excess` (`short_r2_noCross`), `short_r2_tree_excess`, and
`short_transfer_excess` with `short_delVerts_sub_t`, `short_delVerts_sub_s`. -/
theorem short_r2_lift_excess (B : Finset V) (s : ShortState V E) {v : V}
    (hv : v ∈ s.verts \ B) (hatt : s.toM.edgesBetween (s.outComp B v) B = ∅)
    (hforest : s.toM.InPi 0 (s.verts \ B)) (S : Finset V)
    (hS : S ⊆ (s.delVerts (s.outComp B v)).verts) :
    s.toM.excess (s.verts \ S) =
      (s.delVerts (s.outComp B v)).toM.excess ((s.delVerts (s.outComp B v)).verts \ S) := by
  have hT : s.outComp B v ⊆ s.verts := fun x hx => (mem_sdiff.mp (short_outComp_subset s B v hx)).1
  have hvt : ∀ x ∈ (s.delVerts (s.outComp B v)).verts, x ∉ s.outComp B v := fun x hx hxT =>
    (mem_sdiff.mp (show x ∈ s.verts \ s.outComp B v from hx)).2 hxT
  have hTS : s.outComp B v \ S = s.outComp B v := by
    ext x
    constructor
    · intro hx
      exact (mem_sdiff.mp hx).1
    · intro hx
      exact mem_sdiff.mpr ⟨hx, fun hxS => hvt x (hS hxS) hx⟩
  have hY0 : ∀ y ∈ (s.delVerts (s.outComp B v)).verts \ S, y ∉ s.outComp B v :=
    fun y hy => hvt y (mem_sdiff.mp hy).1
  have hdisj : Disjoint ((s.delVerts (s.outComp B v)).verts \ S) (s.outComp B v \ S) :=
    Finset.disjoint_left.mpr fun x hx hy => hY0 x hx (mem_sdiff.mp hy).1
  have hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e,
      x ∈ (s.delVerts (s.outComp B v)).verts \ S → y ∉ s.outComp B v \ S := by
    intro e he x hx y hy hxX hyY
    have hxT : x ∈ s.verts \ s.outComp B v := (mem_sdiff.mp hxX).1
    exact (short_r2_noCross B s v hatt e he x hx y hy hxT) (mem_sdiff.mp hyY).1
  have hX : (s.delVerts (s.outComp B v)).toM.excess ((s.delVerts (s.outComp B v)).verts \ S) =
      s.toM.excess ((s.delVerts (s.outComp B v)).verts \ S) :=
    short_transfer_excess s (s.delVerts (s.outComp B v))
      (short_delVerts_sub_t s (s.outComp B v) _)
      (short_delVerts_sub_s s (s.outComp B v) _ hY0)
  rw [short_r2_split s (s.outComp B v) S hT, short_union_excess s hdisj hno, hTS,
    short_r2_tree_excess B s hv hforest, add_zero]
  exact hX.symm

-- proof of `short_r3_lift_excess` by claude-haiku (fallback, compile round 1)
/-- (R3) excess.
Proof idea: `v ∉ S`. If `u ∉ S`: `short_contract_excess` with `X = s.verts \ S`. If
`u ∈ S`: `short_pendant_deg2` at `v` with edge `e` and `short_transfer_excess` with
`short_contract_sub_t`, `short_contract_sub_s`, as in `short_r3_lift_pi`. -/
theorem short_r3_lift_excess (s : ShortState V E) {u v : V} {e : E}
    (hu : u ∈ s.verts) (hv : v ∈ s.verts) (huv : u ≠ v) (hdv : s.deg v = 2)
    (hlv : ¬ s.HasLoop v) (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) (S : Finset V)
    (hS : S ⊆ (s.contract u v e).verts) :
    s.toM.excess (s.verts \ S) = (s.contract u v e).toM.excess ((s.contract u v e).verts \ S) := by
  have hvS : v ∉ S := fun h => (mem_erase.mp (show v ∈ s.verts.erase v from hS h)).1 rfl
  by_cases huS : u ∈ S
  · have hvS' : v ∈ s.verts \ S := mem_sdiff.mpr ⟨hv, hvS⟩
    have hvY : v ∉ (s.contract u v e).verts \ S := fun hm =>
      (mem_erase.mp (show v ∈ s.verts.erase v from (mem_sdiff.mp hm).1)).1 rfl
    have huY : u ∉ (s.contract u v e).verts \ S := fun hm => (mem_sdiff.mp hm).2 huS
    have hX : (s.contract u v e).toM.excess ((s.contract u v e).verts \ S) =
        s.toM.excess ((s.contract u v e).verts \ S) :=
      short_transfer_excess s (s.contract u v e) (short_contract_sub_t s u v e huY hvY)
        (short_contract_sub_s s hends hvY)
    have heqC : s.verts \ S = insert v ((s.contract u v e).verts \ S) := by
      rw [short_contract_sdiff]
      exact (insert_erase hvS').symm
    have hwe : v ∈ s.ends e := by
      rw [hends]
      exact Sym2.mem_mk_right u v
    have hout : ¬ ∀ y ∈ s.ends e, y ∈ insert v ((s.contract u v e).verts \ S) := by
      intro hall
      have hu2 := hall u (by rw [hends]; exact Sym2.mem_mk_left u v)
      rcases mem_insert.mp hu2 with h1 | h1
      · exact huv h1
      · exact huY h1
    rw [heqC, (short_pendant_deg2 0 s hvY hlv hdv he hwe hout).2, hX]
  · have hu' : u ∈ s.verts \ S := mem_sdiff.mpr ⟨hu, huS⟩
    have hv' : v ∈ s.verts \ S := mem_sdiff.mpr ⟨hv, hvS⟩
    rw [short_contract_sdiff]
    exact (short_contract_excess s huv he hends hu' hv').symm

/-- One step keeps the excess of `H - S`, `S ⊆ V(t)`, in the forest case. -/
theorem short_step_lift_excess {B : Finset V} {s t : ShortState V E}
    (hstep : ShortStep B s t) (hforest : s.toM.InPi 0 (s.verts \ B)) (S : Finset V)
    (hS : S ⊆ t.verts) : s.toM.excess (s.verts \ S) = t.toM.excess (t.verts \ S) := by
  cases hstep with
  | r1 v hv hvB hdeg => exact short_r1_lift_excess s hv hdeg S hS
  | r2 v hv hatt => exact short_r2_lift_excess B s hv hatt hforest S hS
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    exact short_r3_lift_excess s (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 huv hdv hlv he hends S hS

/-- Many steps keep the excess, forest case. -/
theorem short_multi_lift_excess (B : Finset V) {s t : ShortState V E}
    (hst : Relation.ReflTransGen (ShortStep B) s t) :
    s.WF → B ⊆ s.verts → s.toM.InPi 0 (s.verts \ B) → ∀ S : Finset V, S ⊆ t.verts →
      s.toM.excess (s.verts \ S) = t.toM.excess (t.verts \ S) := by
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ S _; rfl
  | head hstep hrest ih =>
    intro hwf hB hpi S hS
    rw [short_step_lift_excess hstep hpi S (hS.trans (short_multi_verts_subset B hrest))]
    exact ih (short_step_wf hstep hwf) (short_step_subset hstep hB) (short_step_pi 0 hstep hpi) S hS

/-! ### (c): projecting a solution -/

-- proof of `short_r1_project` by claude-haiku (fallback, compile round 1)
/-- (R1) projection with `Ŝ = S ∩ t.verts`.
Proof idea: `t.verts \ Ŝ = t.verts \ S` (ext; simp). `Π_r`: `short_inPi_sub` from
`s.verts \ S ⊇ t.verts \ S` with `short_delVerts_sub_t`. Excess: if `v ∈ S`, the sets agree
and `short_transfer_excess` (`short_delVerts_sub_t`, `short_delVerts_sub_s`); if `v ∉ S`,
also `short_pendant_deg1` (`s.verts \ S = insert v (t.verts \ S)`). -/
theorem short_r1_project (r : ℕ) (s : ShortState V E) {v : V} (hv : v ∈ s.verts)
    (hdeg : s.deg v ≤ 1) (S : Finset V) :
    ∃ Shat ⊆ (s.delVerts {v}).verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) →
        (s.delVerts {v}).toM.InPi r ((s.delVerts {v}).verts \ Shat)) ∧
      (s.delVerts {v}).toM.excess ((s.delVerts {v}).verts \ Shat) ≤
        s.toM.excess (s.verts \ S) := by
  have hY0 : ∀ y ∈ (s.delVerts {v}).verts \ S, y ∉ ({v} : Finset V) := by
    intro y hy hyv
    exact (mem_sdiff.mp (show y ∈ s.verts \ {v} from (mem_sdiff.mp hy).1)).2 hyv
  have hX : (s.delVerts {v}).toM.excess ((s.delVerts {v}).verts \ S) =
      s.toM.excess ((s.delVerts {v}).verts \ S) :=
    short_transfer_excess s (s.delVerts {v}) (short_delVerts_sub_t s {v} _)
      (short_delVerts_sub_s s {v} _ hY0)
  have heqT : (s.delVerts {v}).verts \ (S ∩ (s.delVerts {v}).verts) =
      (s.delVerts {v}).verts \ S := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).1⟩
  have hYX : (s.delVerts {v}).verts \ S ⊆ s.verts \ S := fun x hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (show x ∈ s.verts \ {v} from (mem_sdiff.mp hx).1)).1,
      (mem_sdiff.mp hx).2⟩
  refine ⟨S ∩ (s.delVerts {v}).verts, inter_subset_right,
    card_le_card inter_subset_left, ?_, ?_⟩
  · intro h
    rw [heqT]
    exact short_inPi_sub r s (s.delVerts {v}) hYX (short_delVerts_sub_t s {v} _) h
  · rw [heqT]
    by_cases hvS : v ∈ S
    · have heq : s.verts \ S = (s.delVerts {v}).verts \ S := by
        ext x
        by_cases hxv : x = v
        · simp [mem_sdiff, delVerts, hxv, hvS]
        · simp [mem_sdiff, delVerts, hxv]
      rw [heq]
      exact hX.le
    · have hvY : v ∉ (s.delVerts {v}).verts \ S := fun hm =>
        (mem_sdiff.mp (show v ∈ s.verts \ {v} from (mem_sdiff.mp hm).1)).2 (mem_singleton_self v)
      have heq : s.verts \ S = insert v ((s.delVerts {v}).verts \ S) := by
        ext x
        by_cases hxv : x = v
        · simp [mem_sdiff, mem_insert, delVerts, hxv, hv, hvS]
        · simp [mem_sdiff, mem_insert, delVerts, hxv]
      rw [heq, (short_pendant_deg1 r s hvY hdeg).2]
      exact hX.le

-- proof of `short_r2_project` by claude-haiku (fallback, compile round 2)
/-- (R2) projection with `Ŝ = S ∩ t.verts`.
Proof idea: `t.verts \ Ŝ = t.verts \ S`. `Π_r`: `short_inPi_sub` with
`short_delVerts_sub_t`. Excess: `short_r2_split`; `short_union_excess` (no crossing by
`short_r2_noCross`) gives `ex(s.verts \ S) = ex_s(t.verts \ S) + ex_s(T \ S)`, the second
is `≥ 0` (`MGraph.excess_nonneg`), the first is `ex_t(t.verts \ S)`
(`short_transfer_excess`). -/
theorem short_r2_project (r : ℕ) (B : Finset V) (s : ShortState V E) {v : V}
    (hatt : s.toM.edgesBetween (s.outComp B v) B = ∅) (S : Finset V) :
    ∃ Shat ⊆ (s.delVerts (s.outComp B v)).verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) →
        (s.delVerts (s.outComp B v)).toM.InPi r
          ((s.delVerts (s.outComp B v)).verts \ Shat)) ∧
      (s.delVerts (s.outComp B v)).toM.excess ((s.delVerts (s.outComp B v)).verts \ Shat) ≤
        s.toM.excess (s.verts \ S) := by
  have hT : s.outComp B v ⊆ s.verts := fun x hx => (mem_sdiff.mp (short_outComp_subset s B v hx)).1
  have hY0 : ∀ y ∈ (s.delVerts (s.outComp B v)).verts \ S, y ∉ s.outComp B v := fun y hy hyT =>
    (mem_sdiff.mp (show y ∈ s.verts \ s.outComp B v from (mem_sdiff.mp hy).1)).2 hyT
  have hdisj : Disjoint ((s.delVerts (s.outComp B v)).verts \ S) (s.outComp B v \ S) :=
    Finset.disjoint_left.mpr fun x hx hy => hY0 x hx (mem_sdiff.mp hy).1
  have hno : ∀ e ∈ s.edges, ∀ x ∈ s.ends e, ∀ y ∈ s.ends e,
      x ∈ (s.delVerts (s.outComp B v)).verts \ S → y ∉ s.outComp B v \ S := by
    intro e he x hx y hy hxX hyY
    have hxT : x ∈ s.verts \ s.outComp B v := (mem_sdiff.mp hxX).1
    exact (short_r2_noCross B s v hatt e he x hx y hy hxT) (mem_sdiff.mp hyY).1
  have hX : (s.delVerts (s.outComp B v)).toM.excess ((s.delVerts (s.outComp B v)).verts \ S) =
      s.toM.excess ((s.delVerts (s.outComp B v)).verts \ S) :=
    short_transfer_excess s (s.delVerts (s.outComp B v))
      (short_delVerts_sub_t s (s.outComp B v) _)
      (short_delVerts_sub_s s (s.outComp B v) _ hY0)
  have heqT : (s.delVerts (s.outComp B v)).verts \ (S ∩ (s.delVerts (s.outComp B v)).verts) =
      (s.delVerts (s.outComp B v)).verts \ S := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).1⟩
  have hYX : (s.delVerts (s.outComp B v)).verts \ S ⊆ s.verts \ S := fun x hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (show x ∈ s.verts \ s.outComp B v from (mem_sdiff.mp hx).1)).1,
      (mem_sdiff.mp hx).2⟩
  refine ⟨S ∩ (s.delVerts (s.outComp B v)).verts, inter_subset_right,
    card_le_card inter_subset_left, ?_, ?_⟩
  · intro h
    rw [heqT]
    exact short_inPi_sub r s (s.delVerts (s.outComp B v)) hYX
      (short_delVerts_sub_t s (s.outComp B v) _) h
  · rw [heqT, short_r2_split s (s.outComp B v) S hT, short_union_excess s hdisj hno, hX]
    linarith [MGraph.excess_nonneg s.toM (s.outComp B v \ S)]

-- proof of `short_r3_project_out` by claude-haiku (fallback, compile round 1)
/-- (R3) projection, case `u, v ∉ S`, with `Ŝ = S ∩ t.verts`.
Proof idea: `t.verts \ Ŝ = (s.verts \ S).erase v` (ext; simp); `short_contract_inPi` and
`short_contract_excess` with `X = s.verts \ S`. -/
theorem short_r3_project_out (r : ℕ) (s : ShortState V E) {u v : V} {e : E}
    (hu : u ∈ s.verts) (hv : v ∈ s.verts) (huv : u ≠ v) (he : e ∈ s.edges)
    (hends : s.ends e = s(u, v)) (S : Finset V) (huS : u ∉ S) (hvS : v ∉ S) :
    ∃ Shat ⊆ (s.contract u v e).verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) →
        (s.contract u v e).toM.InPi r ((s.contract u v e).verts \ Shat)) ∧
      (s.contract u v e).toM.excess ((s.contract u v e).verts \ Shat) ≤
        s.toM.excess (s.verts \ S) := by
  have hu' : u ∈ s.verts \ S := mem_sdiff.mpr ⟨hu, huS⟩
  have hv' : v ∈ s.verts \ S := mem_sdiff.mpr ⟨hv, hvS⟩
  have heqT : (s.contract u v e).verts \ (S ∩ (s.contract u v e).verts) =
      (s.contract u v e).verts \ S := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).1⟩
  refine ⟨S ∩ (s.contract u v e).verts, inter_subset_right,
    card_le_card inter_subset_left, ?_, ?_⟩
  · intro h
    rw [heqT, short_contract_sdiff]
    exact (short_contract_inPi r s huv he hends hu' hv').mpr h
  · rw [heqT, short_contract_sdiff]
    exact (short_contract_excess s huv he hends hu' hv').le

-- proof of `short_r3_project_v` by claude-haiku (fallback, compile round 1)
/-- (R3) projection, case `v ∈ S`, with `Ŝ = insert u (S ∩ t.verts)`.
Proof idea: `Ŝ ⊆ t.verts` (`u ∈ s.verts.erase v`); `|Ŝ| ≤ |S ∩ t.verts| + 1 ≤ |S|` since
`v ∈ S \ t.verts` (`Finset.card_insert_le`, `Finset.card_lt_card`). Let
`Y = s.verts \ insert u S = t.verts \ Ŝ` (ext; simp). `t` and `s` agree on `Y`
(`short_transfer_*` with `short_contract_sub_t`, `short_contract_sub_s`; `u, v ∉ Y`).
If `u ∈ S`, `Y = s.verts \ S`. If `u ∉ S`, `s.verts \ S = insert u Y` and
`short_pendant_deg2` at `u` with edge `e` (its end `v ∈ S`) gives both claims. -/
theorem short_r3_project_v (r : ℕ) (s : ShortState V E) {u v : V} {e : E}
    (hu : u ∈ s.verts) (hv : v ∈ s.verts) (huv : u ≠ v) (hdu : s.deg u = 2)
    (hlu : ¬ s.HasLoop u) (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) (S : Finset V)
    (hvS : v ∈ S) :
    ∃ Shat ⊆ (s.contract u v e).verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) →
        (s.contract u v e).toM.InPi r ((s.contract u v e).verts \ Shat)) ∧
      (s.contract u v e).toM.excess ((s.contract u v e).verts \ Shat) ≤
        s.toM.excess (s.verts \ S) := by
  have hu_t : u ∈ (s.contract u v e).verts := mem_erase.mpr ⟨huv, hu⟩
  have hsub : insert u (S ∩ (s.contract u v e).verts) ⊆ (s.contract u v e).verts := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]
      exact hu_t
    · exact (mem_inter.mp h).2
  have hcard : (insert u (S ∩ (s.contract u v e).verts)).card ≤ S.card := by
    have h1 := Finset.card_insert_le u (S ∩ (s.contract u v e).verts)
    have h2 : S ∩ (s.contract u v e).verts ⊆ S.erase v := fun x hx =>
      mem_erase.mpr ⟨(mem_erase.mp (show x ∈ s.verts.erase v from (mem_inter.mp hx).2)).1,
        (mem_inter.mp hx).1⟩
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_erase_of_mem hvS
    have h5 : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
    omega
  have hY_eq : (s.contract u v e).verts \ insert u (S ∩ (s.contract u v e).verts) =
      s.verts \ insert u S := by
    ext x
    constructor
    · intro hx
      have hxt : x ∈ s.verts.erase v := (mem_sdiff.mp hx).1
      have hxn := (mem_sdiff.mp hx).2
      refine mem_sdiff.mpr ⟨(mem_erase.mp hxt).2, fun h => ?_⟩
      rcases mem_insert.mp h with h1 | h1
      · exact hxn (by rw [h1]; exact mem_insert_self _ _)
      · exact hxn (mem_insert_of_mem (mem_inter.mpr ⟨h1, hxt⟩))
    · intro hx
      have hxS : x ∉ S := fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem h)
      have hxu : x ≠ u := fun h => (mem_sdiff.mp hx).2 (by rw [h]; exact mem_insert_self u S)
      have hxv : x ≠ v := fun h => hxS (by rw [h]; exact hvS)
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, (mem_sdiff.mp hx).1⟩, fun h => ?_⟩
      rcases mem_insert.mp h with h1 | h1
      · exact hxu h1
      · exact hxS (mem_inter.mp h1).1
  have huY : u ∉ s.verts \ insert u S := fun h => (mem_sdiff.mp h).2 (mem_insert_self u S)
  have hvY : v ∉ s.verts \ insert u S := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hvS)
  have hX : (s.contract u v e).toM.excess (s.verts \ insert u S) =
      s.toM.excess (s.verts \ insert u S) :=
    short_transfer_excess s (s.contract u v e) (short_contract_sub_t s u v e huY hvY)
      (short_contract_sub_s s hends hvY)
  by_cases huS : u ∈ S
  · have huY' : u ∉ s.verts \ S := fun h => (mem_sdiff.mp h).2 huS
    have hvY' : v ∉ s.verts \ S := fun h => (mem_sdiff.mp h).2 hvS
    have hX' : (s.contract u v e).toM.excess (s.verts \ S) = s.toM.excess (s.verts \ S) :=
      short_transfer_excess s (s.contract u v e) (short_contract_sub_t s u v e huY' hvY')
        (short_contract_sub_s s hends hvY')
    refine ⟨insert u (S ∩ (s.contract u v e).verts), hsub, hcard, ?_, ?_⟩
    · intro h
      rw [hY_eq, insert_eq_of_mem huS]
      exact short_inPi_sub r s (s.contract u v e) (subset_refl _)
        (short_contract_sub_t s u v e huY' hvY') h
    · rw [hY_eq, insert_eq_of_mem huS]
      exact hX'.le
  · have hu' : u ∈ s.verts \ S := mem_sdiff.mpr ⟨hu, huS⟩
    have heq2 : s.verts \ S = insert u (s.verts \ insert u S) := by
      ext x
      constructor
      · intro hx
        by_cases hxu : x = u
        · exact mem_insert.mpr (Or.inl hxu)
        · refine mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => ?_⟩))
          rcases mem_insert.mp h with h1 | h1
          · exact hxu h1
          · exact (mem_sdiff.mp hx).2 h1
      · intro hx
        rcases mem_insert.mp hx with h1 | h1
        · rw [h1]
          exact hu'
        · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h1).1, fun h2 => (mem_sdiff.mp h1).2 (mem_insert_of_mem h2)⟩
    have hwe : u ∈ s.ends e := by
      rw [hends]
      exact Sym2.mem_mk_left u v
    have hout : ¬ ∀ y ∈ s.ends e, y ∈ insert u (s.verts \ insert u S) := by
      intro hall
      have hv2 := hall v (by rw [hends]; exact Sym2.mem_mk_right u v)
      rcases mem_insert.mp hv2 with h1 | h1
      · exact huv h1.symm
      · exact hvY h1
    have hpd := short_pendant_deg2 r s huY hlu hdu he hwe hout
    refine ⟨insert u (S ∩ (s.contract u v e).verts), hsub, hcard, ?_, ?_⟩
    · intro h
      rw [hY_eq]
      have h' : s.toM.InPi r (insert u (s.verts \ insert u S)) := by
        rw [← heq2]
        exact h
      exact short_inPi_sub r s (s.contract u v e) (subset_refl _)
        (short_contract_sub_t s u v e huY hvY) ((hpd.1).mp h')
    · rw [hY_eq, heq2, hpd.2]
      exact hX.le

-- proof of `short_r3_project_u` by claude-haiku (fallback, compile round 1)
/-- (R3) projection, case `u ∈ S`, `v ∉ S`, with `Ŝ = S ∩ t.verts`.
Proof idea: `Y = t.verts \ Ŝ = (s.verts \ S).erase v` and `s.verts \ S = insert v Y`;
`t`, `s` agree on `Y` (`u, v ∉ Y`; `short_contract_sub_t`, `short_contract_sub_s`);
`short_pendant_deg2` at `v` with edge `e` (its end `u ∈ S`). -/
theorem short_r3_project_u (r : ℕ) (s : ShortState V E) {u v : V} {e : E}
    (hu : u ∈ s.verts) (hv : v ∈ s.verts) (huv : u ≠ v) (hdv : s.deg v = 2)
    (hlv : ¬ s.HasLoop v) (he : e ∈ s.edges) (hends : s.ends e = s(u, v)) (S : Finset V)
    (huS : u ∈ S) (hvS : v ∉ S) :
    ∃ Shat ⊆ (s.contract u v e).verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) →
        (s.contract u v e).toM.InPi r ((s.contract u v e).verts \ Shat)) ∧
      (s.contract u v e).toM.excess ((s.contract u v e).verts \ Shat) ≤
        s.toM.excess (s.verts \ S) := by
  have hv' : v ∈ s.verts \ S := mem_sdiff.mpr ⟨hv, hvS⟩
  have hsd : (s.contract u v e).verts \ S = (s.verts \ S).erase v := short_contract_sdiff s u v e S
  have heqT : (s.contract u v e).verts \ (S ∩ (s.contract u v e).verts) =
      (s.verts \ S).erase v := by
    rw [← hsd]
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).1⟩
  have hvY : v ∉ (s.verts \ S).erase v := fun h => (mem_erase.mp h).1 rfl
  have huY : u ∉ (s.verts \ S).erase v := fun h =>
    (mem_sdiff.mp (mem_of_mem_erase h)).2 huS
  have hXeq : s.verts \ S = insert v ((s.verts \ S).erase v) := (insert_erase hv').symm
  have hwe : v ∈ s.ends e := by
    rw [hends]
    exact Sym2.mem_mk_right u v
  have hout : ¬ ∀ y ∈ s.ends e, y ∈ insert v ((s.verts \ S).erase v) := by
    intro hall
    have hu2 := hall u (by rw [hends]; exact Sym2.mem_mk_left u v)
    rcases mem_insert.mp hu2 with h1 | h1
    · exact huv h1
    · exact huY h1
  have hpd := short_pendant_deg2 r s hvY hlv hdv he hwe hout
  have hX : (s.contract u v e).toM.excess ((s.verts \ S).erase v) =
      s.toM.excess ((s.verts \ S).erase v) :=
    short_transfer_excess s (s.contract u v e) (short_contract_sub_t s u v e huY hvY)
      (short_contract_sub_s s hends hvY)
  have hE' : s.toM.excess (s.verts \ S) = s.toM.excess (insert v ((s.verts \ S).erase v)) :=
    congrArg (fun Z => s.toM.excess Z) hXeq
  refine ⟨S ∩ (s.contract u v e).verts, inter_subset_right,
    card_le_card inter_subset_left, ?_, ?_⟩
  · intro h
    rw [heqT]
    have h' : s.toM.InPi r (insert v ((s.verts \ S).erase v)) := by
      rw [← hXeq]
      exact h
    exact short_inPi_sub r s (s.contract u v e) (subset_refl _)
      (short_contract_sub_t s u v e huY hvY) ((hpd.1).mp h')
  · rw [heqT, hE', hpd.2]
    exact hX.le

/-- One step: projection of a solution. -/
theorem short_step_project (r : ℕ) {B : Finset V} {s t : ShortState V E}
    (hstep : ShortStep B s t) (S : Finset V) :
    ∃ Shat ⊆ t.verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) → t.toM.InPi r (t.verts \ Shat)) ∧
      t.toM.excess (t.verts \ Shat) ≤ s.toM.excess (s.verts \ S) := by
  cases hstep with
  | r1 v hv hvB hdeg => exact short_r1_project r s hv hdeg S
  | r2 v hv hatt => exact short_r2_project r B s hatt S
  | r3 u v e hu hv huv hdu hdv hlu hlv hnu hnv he hends huniq =>
    by_cases hvS : v ∈ S
    · exact short_r3_project_v r s (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 huv hdu hlu he
        hends S hvS
    · by_cases huS : u ∈ S
      · exact short_r3_project_u r s (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 huv hdv hlv he
          hends S huS hvS
      · exact short_r3_project_out r s (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 huv he
          hends S huS hvS

/-- `A \ (S ∩ A) = A \ S`. -/
theorem short_sdiff_inter (A S : Finset V) : A \ (S ∩ A) = A \ S := by
  ext x; simp only [mem_sdiff, mem_inter]; tauto

/-- Many steps: projection of a solution. -/
theorem short_multi_project (r : ℕ) (B : Finset V) {s t : ShortState V E}
    (hst : Relation.ReflTransGen (ShortStep B) s t) (S : Finset V) :
    ∃ Shat ⊆ t.verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) → t.toM.InPi r (t.verts \ Shat)) ∧
      t.toM.excess (t.verts \ Shat) ≤ s.toM.excess (s.verts \ S) := by
  induction hst generalizing S with
  | refl =>
    refine ⟨S ∩ _, inter_subset_right, card_le_card inter_subset_left, ?_, ?_⟩
    · rw [short_sdiff_inter]; exact id
    · rw [short_sdiff_inter]
  | tail _ hstep ih =>
    obtain ⟨S1, -, hc1, hp1, hx1⟩ := ih S
    obtain ⟨S2, hS2, hc2, hp2, hx2⟩ := short_step_project r hstep S1
    exact ⟨S2, hS2, hc2.trans hc1, fun h => hp2 (hp1 h), hx2.trans hx1⟩

/-! ### (d): size of an outside component of a reduced state -/

-- proof of `short_size_p_pos` by claude-haiku (fallback, compile round 1)
/-- `p ≥ 1`: otherwise (R2) applies.
Proof idea: by contradiction, `card = 0` gives `edgesBetween … = ∅`
(`Finset.card_eq_zero`), and `ShortStep.r2 t v hv` contradicts `hred`. -/
theorem short_size_p_pos (B : Finset V) {t : ShortState V E} (hred : Reduced B t) {v : V}
    (hv : v ∈ t.verts \ B) : 1 ≤ (t.toM.edgesBetween (t.outComp B v) B).card := by
  by_contra hc
  have h0 : (t.toM.edgesBetween (t.outComp B v) B).card = 0 := by omega
  have hatt : t.toM.edgesBetween (t.outComp B v) B = ∅ := Finset.card_eq_zero.mp h0
  exact hred _ (ShortStep.r2 t v hv hatt)

-- proof of `short_size_deg` by claude-haiku (fallback, compile round 1)
/-- Every outside vertex has degree at least two: otherwise (R1) applies.
Proof idea: by contradiction, `ShortStep.r1 t x`. -/
theorem short_size_deg (B : Finset V) {t : ShortState V E} (hred : Reduced B t) {x : V}
    (hx : x ∈ t.verts \ B) : 2 ≤ t.deg x := by
  by_contra hc
  have hd : t.deg x ≤ 1 := by omega
  have hvB : x ∉ B := (mem_sdiff.mp hx).2
  exact hred _ (ShortStep.r1 t x (mem_sdiff.mp hx).1 hvB hd)

-- proof of `short_size_edge_cases` by claude-haiku (fallback, compile round 1)
/-- A live edge at a vertex of the outside component `T'` lies inside `T'` or is an
attachment edge.
Proof idea: let `y` be another end; by `hwf`, `y ∈ t.verts`. If every end is in `T'`, left.
Otherwise some end `y ∉ T'`, `y ≠ x`, `t.ends e = s(x, y)` (`Sym2.mem_and_mem_iff`). If
`y ∈ B`, right. If `y ∉ B`, `x ~ y` in `t.toM.adjGraph (t.verts \ B)` (`short_adj_iff`), so
`y ∈ T'` (`short_compVerts_closed`); contradiction. -/
theorem short_size_edge_cases (B : Finset V) {t : ShortState V E} (hwf : t.WF) (v : V)
    {e : E} (he : e ∈ t.edges) {x : V} (hx : x ∈ t.outComp B v) (hxe : x ∈ t.ends e) :
    (∀ y ∈ t.ends e, y ∈ t.outComp B v) ∨ ∃ a ∈ t.outComp B v, ∃ b ∈ B, t.ends e = s(a, b) := by
  by_cases hall : ∀ y ∈ t.ends e, y ∈ t.outComp B v
  · exact Or.inl hall
  · right
    push_neg at hall
    obtain ⟨y, hy, hyT⟩ := hall
    have hyV : y ∈ t.verts := hwf e he y hy
    have hxX : x ∈ t.verts \ B := short_outComp_subset t B v hx
    have hxy : x ≠ y := fun h => hyT (by rw [← h]; exact hx)
    have hEq : t.ends e = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hxe, hy⟩
    by_cases hyB : y ∈ B
    · exact ⟨x, hx, y, hyB, hEq⟩
    · exfalso
      have hyX : y ∈ t.verts \ B := mem_sdiff.mpr ⟨hyV, hyB⟩
      have hadj : (t.toM.adjGraph (t.verts \ B)).Adj x y :=
        (short_adj_iff t (t.verts \ B) x y).mpr ⟨hxX, hyX, hxy, e, he, hEq⟩
      exact hyT (short_compVerts_closed t.toM hx hadj)

-- proof of `short_size_contrib` by claude-haiku (fallback, compile round 1)
open Classical in
/-- Contribution of one live edge to the degree sum over `T'`: 2 for an edge inside `T'`,
1 for an attachment edge, 0 otherwise.
Proof idea: write `t.ends e = s(a, b)` (`Sym2.ind`) and use `short_sym2_sum`; `T'` is
disjoint from `B` (`short_outComp_subset`). If both ends are in `T'`: `1 + 1`, and it is
not an attachment edge (`s(a, b) = s(a', b')` with `b' ∈ B` puts an end in `B`). If exactly
one is in `T'`, by `short_size_edge_cases` it is an attachment edge. If none: neither case
holds (an attachment edge has an end in `T'`). -/
theorem short_size_contrib (B : Finset V) {t : ShortState V E} (hwf : t.WF) (v : V)
    {e : E} (he : e ∈ t.edges) :
    ∑ x ∈ t.outComp B v, (if t.ends e = s(x, x) then 2 else if x ∈ t.ends e then 1 else 0) =
      (if ∀ y ∈ t.ends e, y ∈ t.outComp B v then 2 else 0) +
        (if ∃ a ∈ t.outComp B v, ∃ b ∈ B, t.ends e = s(a, b) then 1 else 0) := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : V, t.ends e = s(p, q) :=
    Sym2.ind (f := fun z => ∃ p q : V, z = s(p, q)) (fun p q => ⟨p, q, rfl⟩) (t.ends e)
  have hBW : ∀ x ∈ t.outComp B v, x ∉ B := fun x hx =>
    (mem_sdiff.mp (short_outComp_subset t B v hx)).2
  have hcond1 : p ∈ t.outComp B v → q ∈ t.outComp B v ∨ q ∈ B := by
    intro hpW
    have hpe : p ∈ t.ends e := by
      rw [hpq]
      exact Sym2.mem_mk_left p q
    have hqe : q ∈ t.ends e := by
      rw [hpq]
      exact Sym2.mem_mk_right p q
    rcases short_size_edge_cases B hwf v he hpW hpe with hall | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl (hall q hqe)
    · have hq' : q ∈ s(a, b) := by
        rw [← hab, hpq]
        exact Sym2.mem_mk_right p q
      rcases Sym2.mem_iff.mp hq' with h1 | h1
      · exact Or.inl (by rw [h1]; exact ha)
      · exact Or.inr (by rw [h1]; exact hb)
  have hcond2 : q ∈ t.outComp B v → p ∈ t.outComp B v ∨ p ∈ B := by
    intro hqW
    have hpe : p ∈ t.ends e := by
      rw [hpq]
      exact Sym2.mem_mk_left p q
    have hqe : q ∈ t.ends e := by
      rw [hpq]
      exact Sym2.mem_mk_right p q
    rcases short_size_edge_cases B hwf v he hqW hqe with hall | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl (hall p hpe)
    · have hp' : p ∈ s(a, b) := by
        rw [← hab, hpq]
        exact Sym2.mem_mk_left p q
      rcases Sym2.mem_iff.mp hp' with h1 | h1
      · exact Or.inl (by rw [h1]; exact ha)
      · exact Or.inr (by rw [h1]; exact hb)
  rw [hpq, short_sym2_sum]
  by_cases hpW : p ∈ t.outComp B v <;> by_cases hqW : q ∈ t.outComp B v
  · have hA : ∀ y ∈ s(p, q), y ∈ t.outComp B v := by
      intro y hy
      rcases Sym2.mem_iff.mp hy with h | h
      · rw [h]
        exact hpW
      · rw [h]
        exact hqW
    have hE : ¬ ∃ a ∈ t.outComp B v, ∃ b ∈ B, s(p, q) = s(a, b) := by
      rintro ⟨a, ha, b, hb, hab⟩
      have hb' : b ∈ s(p, q) := by
        rw [hab]
        exact Sym2.mem_mk_right a b
      rcases Sym2.mem_iff.mp hb' with h | h
      · exact hBW p hpW (by rw [← h]; exact hb)
      · exact hBW q hqW (by rw [← h]; exact hb)
    rw [if_pos hA, if_neg hE, if_pos hpW, if_pos hqW] <;> norm_num
  · have hqB : q ∈ B := (hcond1 hpW).resolve_left hqW
    have hA : ¬ ∀ y ∈ s(p, q), y ∈ t.outComp B v := fun hA => hqW (hA q (Sym2.mem_mk_right p q))
    have hE : ∃ a ∈ t.outComp B v, ∃ b ∈ B, s(p, q) = s(a, b) := ⟨p, hpW, q, hqB, rfl⟩
    rw [if_neg hA, if_pos hE, if_pos hpW, if_neg hqW] <;> norm_num
  · have hpB : p ∈ B := (hcond2 hqW).resolve_left hpW
    have hA : ¬ ∀ y ∈ s(p, q), y ∈ t.outComp B v := fun hA => hpW (hA p (Sym2.mem_mk_left p q))
    have hE : ∃ a ∈ t.outComp B v, ∃ b ∈ B, s(p, q) = s(a, b) :=
      ⟨q, hqW, p, hpB, Sym2.eq_swap⟩
    rw [if_neg hA, if_pos hE, if_neg hpW, if_pos hqW] <;> norm_num
  · have hA : ¬ ∀ y ∈ s(p, q), y ∈ t.outComp B v := fun hA => hpW (hA p (Sym2.mem_mk_left p q))
    have hE : ¬ ∃ a ∈ t.outComp B v, ∃ b ∈ B, s(p, q) = s(a, b) := by
      rintro ⟨a, ha, b, hb, hab⟩
      have ha' : a ∈ s(p, q) := by
        rw [hab]
        exact Sym2.mem_mk_left a b
      rcases Sym2.mem_iff.mp ha' with h | h
      · exact hpW (by rw [← h]; exact ha)
      · exact hqW (by rw [← h]; exact ha)
    rw [if_neg hA, if_neg hE, if_neg hpW, if_neg hqW] <;> norm_num

-- proof of `short_size_degSum` by claude-haiku (fallback, compile round 1)
/-- Degree sum over `T'`: `∑ deg = 2 |E(T')| + p`.
Proof idea: unfold `deg`; `Finset.sum_comm`; `short_size_contrib` for each live edge;
`Finset.sum_add_distrib`, `Finset.sum_ite`/`Finset.sum_boole` give `2 * card + card` of the
two filters, which are `short_card_compEdges` (note `outComp B v` unfolds to
`t.toM.compVerts (t.verts \ B) v`) and `short_card_edgesBetween`. -/
theorem short_size_degSum (B : Finset V) {t : ShortState V E} (hwf : t.WF) (v : V) :
    ∑ x ∈ t.outComp B v, t.deg x =
      2 * (t.toM.compEdges (t.verts \ B) v).card +
        (t.toM.edgesBetween (t.outComp B v) B).card := by
  have hWc : t.outComp B v = t.toM.compVerts (t.verts \ B) v := rfl
  have hA : ∑ e ∈ t.edges, (if ∀ y ∈ t.ends e, y ∈ t.outComp B v then 2 else 0) =
      2 * (t.toM.compEdges (t.verts \ B) v).card := by
    rw [hWc, short_card_compEdges, Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hall : ∀ y ∈ t.ends e, y ∈ t.toM.compVerts (t.verts \ B) v
    · simp [hall]
    · simp [hall]
  have hB : ∑ e ∈ t.edges, (if ∃ a ∈ t.outComp B v, ∃ b ∈ B, t.ends e = s(a, b) then 1 else 0) =
      (t.toM.edgesBetween (t.outComp B v) B).card := by
    rw [short_card_edgesBetween, Finset.card_filter]
  simp only [ShortState.deg]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun e he => short_size_contrib B hwf v he),
    Finset.sum_add_distrib, hA, hB]

-- proof of `short_size_P_card` by claude-haiku (fallback, compile round 1)
open Classical in
/-- At most `p` vertices of `T'` have a neighbour in `B`.
Proof idea: `short_card_edgesBetween`; for each such `x` choose (`Classical.choose`) a live
edge with ends `s(x, b)`, `b ∈ B`; it lies in the attachment filter, and the choice is
injective since `x` is the unique end of the edge in `T'` (`T' ∩ B = ∅`, `Sym2.eq_iff`);
`Finset.card_le_card_of_injOn`. -/
theorem short_size_P_card (B : Finset V) {t : ShortState V E} (v : V) :
    ((t.outComp B v).filter (fun x => ∃ b ∈ B, t.Adj x b)).card ≤
      (t.toM.edgesBetween (t.outComp B v) B).card := by
  have hBW : ∀ x ∈ t.outComp B v, x ∉ B := fun x hx =>
    (mem_sdiff.mp (short_outComp_subset t B v hx)).2
  rw [short_card_edgesBetween]
  refine Finset.card_le_card_of_forall_subsingleton
    (r := fun (x : V) (e : E) => ∃ b ∈ B, t.ends e = s(x, b)) ?_ ?_
  · intro x hx
    obtain ⟨hxW, b, hb, e, he, hend⟩ := Finset.mem_filter.mp hx
    exact ⟨e, Finset.mem_filter.mpr ⟨he, x, hxW, b, hb, hend⟩, b, hb, hend⟩
  · intro e _ x hx y hy
    obtain ⟨hxP, b1, hb1, hxe⟩ := hx
    obtain ⟨hyP, b2, hb2, hye⟩ := hy
    have hxW : x ∈ t.outComp B v := (Finset.mem_filter.mp hxP).1
    have hxy : x ∈ s(y, b2) := by
      rw [← hye, hxe]
      exact Sym2.mem_mk_left x b1
    rcases Sym2.mem_iff.mp hxy with h | h
    · exact h
    · exact absurd (show x ∈ B by rw [h]; exact hb2) (hBW x hxW)

-- proof of `short_size_R_card` by claude-haiku (fallback, compile round 1)
open Classical in
/-- The set `R` of vertices of `T'` with degree `≥ 3` or a neighbour in `B` has
`|R| ≤ 2p + 2|E(T')| - 2|T'|` (that is, `2p + 2e - 2`).
Proof idea: `R ⊆ T'.filter (3 ≤ deg) ∪ P` (`Finset.card_union_le`,
`Finset.filter_or`); `short_card_filter_le_sum` (degrees `≥ 2` by `short_size_deg`) with
`short_size_degSum` (cast to `ℤ`, `Finset.sum_sub_distrib`) bounds the first part by
`2|E(T')| + p - 2|T'|`; `short_size_P_card` bounds `P` by `p`. -/
theorem short_size_R_card (B : Finset V) {t : ShortState V E} (hwf : t.WF)
    (hred : Reduced B t) (v : V) :
    (((t.outComp B v).filter (fun x => 3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b)).card : ℤ) ≤
      2 * ((t.toM.edgesBetween (t.outComp B v) B).card : ℤ) +
        2 * ((t.toM.compEdges (t.verts \ B) v).card : ℤ) - 2 * ((t.outComp B v).card : ℤ) := by
  classical
  have hW : ∀ x ∈ t.outComp B v, 2 ≤ t.deg x := fun x hx =>
    short_size_deg B hred (short_outComp_subset t B v hx)
  have h3 : ((((t.outComp B v).filter (fun x => 3 ≤ t.deg x)).card : ℕ) : ℤ) ≤
      ∑ x ∈ t.outComp B v, ((t.deg x : ℤ) - 2) :=
    short_card_filter_le_sum _ _ hW
  have hdeg := short_size_degSum B hwf v
  have hdegZ : ((∑ x ∈ t.outComp B v, t.deg x : ℕ) : ℤ) =
      2 * ((t.toM.compEdges (t.verts \ B) v).card : ℤ) +
        ((t.toM.edgesBetween (t.outComp B v) B).card : ℤ) := by
    rw [hdeg]
    norm_cast
  have hsum : ∑ x ∈ t.outComp B v, ((t.deg x : ℤ) - 2) =
      ((∑ x ∈ t.outComp B v, t.deg x : ℕ) : ℤ) - 2 * ((t.outComp B v).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hP : (((t.outComp B v).filter (fun x => ∃ b ∈ B, t.Adj x b)).card : ℤ) ≤
      ((t.toM.edgesBetween (t.outComp B v) B).card : ℤ) := by
    exact_mod_cast short_size_P_card B v
  have hU : (((t.outComp B v).filter (fun x => 3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b)).card : ℤ) ≤
      (((t.outComp B v).filter (fun x => 3 ≤ t.deg x)).card : ℤ) +
        (((t.outComp B v).filter (fun x => ∃ b ∈ B, t.Adj x b)).card : ℤ) := by
    have hun := Finset.card_union_le ((t.outComp B v).filter (fun x => 3 ≤ t.deg x))
      ((t.outComp B v).filter (fun x => ∃ b ∈ B, t.Adj x b))
    rw [← Finset.filter_or] at hun
    exact_mod_cast hun
  linarith

-- proof of `short_size_closed` by claude-haiku (fallback, compile round 2)
/-- A set `W ∋ x` closed under live edges (every live edge at a vertex of `W` has all its
ends in `W`) contains the whole outside component `T'` of `x`.
Proof idea: `x ∈ T'`, so `T'` is the component of `x` (`short_compVerts_eq_of_mem`);
`short_reach_map` with `f = id`, `P := (· ∈ W)`: an adjacency `a ~ b` comes from a live edge
with ends `s(a, b)` (`short_adj_iff`), which contains `a ∈ W`, so `b ∈ W`. -/
theorem short_size_closed (B : Finset V) (t : ShortState V E) (v : V) (W : Finset V)
    (hW : ∀ a ∈ W, ∀ e ∈ t.edges, a ∈ t.ends e → ∀ y ∈ t.ends e, y ∈ W)
    {x : V} (hx : x ∈ t.outComp B v) (hxW : x ∈ W) : t.outComp B v ⊆ W := by
  classical
  intro y hy
  have hyR : (t.toM.adjGraph (t.verts \ B)).Reachable v y := (Finset.mem_filter.mp hy).2
  have hxR : (t.toM.adjGraph (t.verts \ B)).Reachable v x := (Finset.mem_filter.mp hx).2
  have hreach : (t.toM.adjGraph (t.verts \ B)).Reachable x y := hxR.symm.trans hyR
  have hstep : ∀ a b, a ∈ W → (t.toM.adjGraph (t.verts \ B)).Adj a b →
      b ∈ W ∧ (t.toM.adjGraph (t.verts \ B)).Reachable (id a) (id b) := by
    intro a b ha hab
    obtain ⟨_, _, _, e, he, hend⟩ := (short_adj_iff t (t.verts \ B) a b).mp hab
    have haE : a ∈ t.ends e := by
      rw [hend]
      exact Sym2.mem_mk_left a b
    have hbE : b ∈ t.ends e := by
      rw [hend]
      exact Sym2.mem_mk_right a b
    exact ⟨hW a ha e he haE b hbE, hab.reachable⟩
  exact (short_reach_map _ _ id (fun a => a ∈ W) hstep hxW hreach).1

-- proof of `short_size_no_att` by claude-haiku (fallback, compile round 1)
/-- If no vertex of `T'` has a neighbour in `B`, then `p = 0`.
Proof idea: `short_card_edgesBetween`, `Finset.card_eq_zero`, `Finset.filter_eq_empty_iff`:
an attachment edge with ends `s(a, b)` gives `t.Adj a b`. -/
theorem short_size_no_att (B : Finset V) (t : ShortState V E) (v : V)
    (h : ∀ a ∈ t.outComp B v, ∀ b ∈ B, ¬ t.Adj a b) :
    (t.toM.edgesBetween (t.outComp B v) B).card = 0 := by
  rw [short_card_edgesBetween, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hex
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  exact h a ha b hb ⟨e, he, hab⟩

-- proof of `short_size_D_noLoop` by claude-haiku (fallback, compile round 1)
/-- A degree-two vertex of `T'` without neighbours in `B` has no loop.
Proof idea: a loop `e` at `x` is its only live edge (`short_deg_loop_unique`); so `{x}` is
closed under live edges (the only edge at `x` has ends `s(x, x)`), `T' ⊆ {x}`
(`short_size_closed`), and `short_size_no_att` gives `p = 0`, contradicting
`short_size_p_pos`. -/
theorem short_size_D_noLoop (B : Finset V) {t : ShortState V E} (hred : Reduced B t)
    {v : V} (hv : v ∈ t.verts \ B) {x : V} (hx : x ∈ t.outComp B v) (hd : t.deg x = 2)
    (hnb : ∀ b ∈ B, ¬ t.Adj x b) : ¬ t.HasLoop x := by
  rintro ⟨e, he, hloop⟩
  have hdegE : t.deg x = ∑ z ∈ t.edges, (if t.ends z = s(x, x) then 2 else if x ∈ t.ends z then 1 else 0) := rfl
  have hclaim : ∀ e' ∈ t.edges, x ∈ t.ends e' → t.ends e' = s(x, x) := by
    intro e' he' hxe'
    by_contra hne
    have hne' : e' ≠ e := fun h => hne (by rw [h]; exact hloop)
    have hsub : ({e, e'} : Finset E) ⊆ t.edges :=
      Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr he'⟩
    have key : (if t.ends e = s(x, x) then 2 else if x ∈ t.ends e then 1 else 0) +
        (if t.ends e' = s(x, x) then 2 else if x ∈ t.ends e' then 1 else 0) ≤
        ∑ z ∈ t.edges, (if t.ends z = s(x, x) then 2 else if x ∈ t.ends z then 1 else 0) := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun z => if t.ends z = s(x, x) then 2 else if x ∈ t.ends z then 1 else 0)
        (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hne'.symm] at h
    rw [if_pos hloop, if_neg hne, if_pos hxe', ← hdegE] at key
    omega
  have hW : ∀ a ∈ ({x} : Finset V), ∀ e' ∈ t.edges, a ∈ t.ends e' →
      ∀ y ∈ t.ends e', y ∈ ({x} : Finset V) := by
    intro a ha e' he' hae' y hy
    rw [Finset.mem_singleton] at ha ⊢
    rw [ha] at hae'
    rw [hclaim e' he' hae'] at hy
    rcases Sym2.mem_iff.mp hy with h | h <;> exact h
  have hsub1 : t.outComp B v ⊆ {x} :=
    short_size_closed B t v {x} hW hx (Finset.mem_singleton_self x)
  have hnoatt : ∀ a ∈ t.outComp B v, ∀ b ∈ B, ¬ t.Adj a b := by
    intro a ha b hb hadj
    have hax : a = x := Finset.mem_singleton.mp (hsub1 ha)
    rw [hax] at hadj
    exact hnb b hb hadj
  have h0 := short_size_no_att B t v hnoatt
  have hp := short_size_p_pos B hred hv
  omega

-- proof of `short_size_D_double` by claude-haiku (fallback, compile round 1)
/-- Two degree-two vertices of `T'` without neighbours in `B` are not joined by two
parallel edges.
Proof idea: `e1`, `e2` are the two live edges at `x` and at `y`
(`short_card_le_deg`: the filter at `x` contains `{e1, e2}` and has card `≤ 2`, so it is
`{e1, e2}`; same for `y`). So `{x, y}` is closed under live edges, `T' ⊆ {x, y}`
(`short_size_closed`) and no vertex of `T'` has a neighbour in `B`; `short_size_no_att`
contradicts `short_size_p_pos`. -/
theorem short_size_D_double (B : Finset V) {t : ShortState V E} (hred : Reduced B t)
    {v : V} (hv : v ∈ t.verts \ B) {x y : V} (hx : x ∈ t.outComp B v)
    (hdx : t.deg x = 2) (hdy : t.deg y = 2) (hnx : ∀ b ∈ B, ¬ t.Adj x b)
    (hny : ∀ b ∈ B, ¬ t.Adj y b) (hxy : x ≠ y) {e1 e2 : E} (he1 : e1 ∈ t.edges)
    (he2 : e2 ∈ t.edges) (hne : e1 ≠ e2) (h1 : t.ends e1 = s(x, y))
    (h2 : t.ends e2 = s(x, y)) : False := by
  have aux1 : ∀ (a : V) (k l m : E), k ≠ l → k ≠ m → l ≠ m → k ∈ t.edges → l ∈ t.edges →
      m ∈ t.edges → a ∈ t.ends k → a ∈ t.ends l → a ∈ t.ends m → 3 ≤ t.deg a := by
    intro a k l m hkl hkm hlm hk hl hm hak hal ham
    have hsub : ({k, l, m} : Finset E) ⊆ t.edges := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h] <;> assumption
    have hdegE : t.deg a =
        ∑ z ∈ t.edges, (if t.ends z = s(a, a) then 2 else if a ∈ t.ends z then 1 else 0) := rfl
    have key : (if t.ends k = s(a, a) then 2 else if a ∈ t.ends k then 1 else 0) +
        ((if t.ends l = s(a, a) then 2 else if a ∈ t.ends l then 1 else 0) +
          (if t.ends m = s(a, a) then 2 else if a ∈ t.ends m then 1 else 0)) ≤ t.deg a := by
      rw [hdegE]
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun z => if t.ends z = s(a, a) then 2 else if a ∈ t.ends z then 1 else 0)
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert (by simp [hkl, hkm]), Finset.sum_pair hlm] at h
      exact h
    have g : ∀ z, a ∈ t.ends z → 1 ≤ (if t.ends z = s(a, a) then 2 else if a ∈ t.ends z then 1 else 0) :=
      fun z hz => by
        by_cases hl' : t.ends z = s(a, a) <;> simp [hl', hz]
    have gk := g k hak
    have gl := g l hal
    have gm := g m ham
    omega
  have hcl : ∀ a ∈ ({x, y} : Finset V), ∀ e' ∈ t.edges, a ∈ t.ends e' →
      ∀ z ∈ t.ends e', z ∈ ({x, y} : Finset V) := by
    intro a ha e' he' hae' z hz
    have ha' : a = x ∨ a = y := by simpa using ha
    have hdeg_a : t.deg a = 2 := by
      rcases ha' with h | h <;> rw [h]
      · exact hdx
      · exact hdy
    have haE : ∀ e0 : E, t.ends e0 = s(x, y) → a ∈ t.ends e0 := fun e0 he0 => by
      rw [he0, Sym2.mem_iff]
      exact ha'
    have hmem : e' = e1 ∨ e' = e2 := by
      by_contra hc
      push_neg at hc
      have h3 := aux1 a e1 e2 e' hne (Ne.symm hc.1) (Ne.symm hc.2) he1 he2 he' (haE e1 h1)
        (haE e2 h2) hae'
      rw [hdeg_a] at h3
      omega
    have hends : t.ends e' = s(x, y) := by
      rcases hmem with h | h
      · rw [h]
        exact h1
      · rw [h]
        exact h2
    rw [hends] at hz
    rcases Sym2.mem_iff.mp hz with h | h <;> rw [h] <;> simp
  have hsub1 : t.outComp B v ⊆ ({x, y} : Finset V) :=
    short_size_closed B t v {x, y} hcl hx (Finset.mem_insert_self x {y})
  have hnoatt : ∀ a ∈ t.outComp B v, ∀ b ∈ B, ¬ t.Adj a b := by
    intro a ha b hb hadj
    rcases Finset.mem_insert.mp (hsub1 ha) with h | h
    · rw [h] at hadj
      exact hnx b hb hadj
    · rw [Finset.mem_singleton.mp h] at hadj
      exact hny b hb hadj
  have h0 := short_size_no_att B t v hnoatt
  have hp := short_size_p_pos B hred hv
  omega

-- proof of `short_size_D_indep` by claude-haiku (fallback, compile round 1)
/-- Two degree-two vertices of `T'` without neighbours in `B` are not adjacent.
Proof idea: `y ∈ t.verts` by `hwf`, `y ∉ B` (else `t.Adj x y` contradicts `hnx`), so
`x ~ y` in `t.toM.adjGraph (t.verts \ B)` and `y ∈ T'` (`short_compVerts_closed` via
`short_adj_iff`); both are in
`t.verts \ B` (`short_outComp_subset`), and have no loops (`short_size_D_noLoop`). If
another live edge `e' ≠ e` has ends `s(x, y)`, `short_size_D_double`. Otherwise `e` is the
unique such edge and `ShortStep.r3 t x y e` applies, contradicting `hred`. -/
theorem short_size_D_indep (B : Finset V) {t : ShortState V E} (hwf : t.WF) (hred : Reduced B t)
    {v : V} (hv : v ∈ t.verts \ B) {x y : V} (hx : x ∈ t.outComp B v)
    (hdx : t.deg x = 2) (hdy : t.deg y = 2) (hnx : ∀ b ∈ B, ¬ t.Adj x b)
    (hny : ∀ b ∈ B, ¬ t.Adj y b) (hxy : x ≠ y) {e : E} (he : e ∈ t.edges)
    (hends : t.ends e = s(x, y)) : False := by
  have hxX : x ∈ t.verts \ B := short_outComp_subset t B v hx
  have hyB : y ∉ B := fun hyB => hnx y hyB ⟨e, he, hends⟩
  have hyV : y ∈ t.verts := hwf e he y (by rw [hends]; exact Sym2.mem_mk_right x y)
  have hyX : y ∈ t.verts \ B := mem_sdiff.mpr ⟨hyV, hyB⟩
  have hadj : (t.toM.adjGraph (t.verts \ B)).Adj x y :=
    (short_adj_iff t (t.verts \ B) x y).mpr ⟨hxX, hyX, hxy, e, he, hends⟩
  have hyT : y ∈ t.outComp B v := short_compVerts_closed t.toM hx hadj
  by_cases hc : ∃ e' ∈ t.edges, e' ≠ e ∧ t.ends e' = s(x, y)
  · obtain ⟨e', he', hne, hend'⟩ := hc
    exact short_size_D_double B hred hv hx hdx hdy hnx hny hxy he he' (Ne.symm hne) hends hend'
  · have hlu := short_size_D_noLoop B hred hv hx hdx hnx
    have hlv := short_size_D_noLoop B hred hv hyT hdy hny
    have huniq : ∀ e' ∈ t.edges, t.ends e' = s(x, y) → e' = e := by
      intro e' he' hend'
      by_contra hne
      exact hc ⟨e', he', hne, hend'⟩
    exact hred _ (ShortStep.r3 t x y e hxX hyX hxy hdx hdy hlu hlv hnx hny he hends huniq)

-- proof of `short_size_D_card` by claude-haiku (fallback, compile round 1)
open Classical in
/-- The set `D` of degree-two vertices of `T'` without neighbours in `B` satisfies
`2|D| ≤ |E(T')|`.
Proof idea: for `x ∈ D` let `F x = t.edges.filter (x ∈ t.ends ·)`; `(F x).card = 2`
(`short_deg_eq_card`, `short_size_D_noLoop`, `short_size_deg` and `¬ 3 ≤ deg`). Each
`F x` lies in the filter of edges inside `T'` (`short_size_edge_cases`; an attachment edge
at `x` would give `t.Adj x b`, or put `x ∈ B`). The `F x` are pairwise disjoint: an edge at
`x ≠ y` has ends `s(x, y)` (`Sym2.mem_and_mem_iff`), excluded by `short_size_D_indep`.
`Finset.card_biUnion`, `Finset.card_le_card`, `short_card_compEdges`. -/
theorem short_size_D_card (B : Finset V) {t : ShortState V E} (hwf : t.WF)
    (hred : Reduced B t) {v : V} (hv : v ∈ t.verts \ B) :
    2 * ((t.outComp B v).filter (fun x => ¬ (3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b))).card ≤
      (t.toM.compEdges (t.verts \ B) v).card := by
  classical
  set W := t.outComp B v with hWdef
  set D := W.filter (fun x => ¬ (3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b)) with hDdef
  have hWB : ∀ x ∈ W, x ∉ B := fun x hx => (mem_sdiff.mp (short_outComp_subset t B v hx)).2
  have hDmem : ∀ x ∈ D, x ∈ W ∧ ¬ (3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b) :=
    fun x hx => Finset.mem_filter.mp hx
  have hDdeg : ∀ x ∈ D, t.deg x = 2 := by
    intro x hx
    obtain ⟨hxW, hnot⟩ := hDmem x hx
    have h2 := short_size_deg B hred (short_outComp_subset t B v hxW)
    have h3 : ¬ 3 ≤ t.deg x := fun h => hnot (Or.inl h)
    omega
  have hDnb : ∀ x ∈ D, ∀ b ∈ B, ¬ t.Adj x b :=
    fun x hx b hb hadj => (hDmem x hx).2 (Or.inr ⟨b, hb, hadj⟩)
  have hDloop : ∀ x ∈ D, ¬ t.HasLoop x :=
    fun x hx => short_size_D_noLoop B hred hv (hDmem x hx).1 (hDdeg x hx) (hDnb x hx)
  have hinc : ∀ x ∈ D, ∑ e ∈ t.edges, (if x ∈ t.ends e then 1 else 0) = 2 := by
    intro x hx
    have hdeg := hDdeg x hx
    have hpt : ∀ e ∈ t.edges, (if t.ends e = s(x, x) then 2 else if x ∈ t.ends e then 1 else 0) =
        (if x ∈ t.ends e then 1 else 0) := by
      intro e he
      by_cases hxe : x ∈ t.ends e
      · have hne : t.ends e ≠ s(x, x) := fun h' => hDloop x hx ⟨e, he, h'⟩
        rw [if_neg hne]
      · have hne : t.ends e ≠ s(x, x) := fun h' => hxe (by rw [h']; exact Sym2.mem_mk_left x x)
        rw [if_neg hne]
    have hdeg' : t.deg x =
        ∑ e ∈ t.edges, (if t.ends e = s(x, x) then 2 else if x ∈ t.ends e then 1 else 0) := rfl
    rw [Finset.sum_congr rfl hpt] at hdeg'
    omega
  have hpt2 : ∀ e ∈ t.edges, ∑ x ∈ D, (if x ∈ t.ends e then 1 else 0) ≤
      (if ∀ z ∈ t.ends e, z ∈ W then 1 else 0) := by
    intro e he
    by_cases hall : ∀ z ∈ t.ends e, z ∈ W
    · rw [if_pos hall, ← Finset.card_filter]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      have hEq : t.ends e = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨ha.2, hb.2⟩
      exact short_size_D_indep B hwf hred hv (hDmem a ha.1).1 (hDdeg a ha.1) (hDdeg b hb.1)
        (hDnb a ha.1) (hDnb b hb.1) hab he hEq
    · rw [if_neg hall]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hxe : x ∈ t.ends e
      · exfalso
        rcases short_size_edge_cases B hwf v he (hDmem x hx).1 hxe with hall' | ⟨a, ha, b, hb, hEq⟩
        · exact hall hall'
        · rcases Sym2.mem_iff.mp (show x ∈ s(a, b) by rw [← hEq]; exact hxe) with h | h
          · exact hDnb x hx b hb ⟨e, he, by rw [hEq, h]⟩
          · exact hWB x (hDmem x hx).1 (by rw [h]; exact hb)
      · rw [if_neg hxe]
  have hsw : ∑ x ∈ D, ∑ e ∈ t.edges, (if x ∈ t.ends e then 1 else 0) =
      ∑ e ∈ t.edges, ∑ x ∈ D, (if x ∈ t.ends e then 1 else 0) := Finset.sum_comm
  have hD2 : ∑ x ∈ D, ∑ e ∈ t.edges, (if x ∈ t.ends e then 1 else 0) = D.card * 2 := by
    rw [Finset.sum_congr rfl hinc, Finset.sum_const, smul_eq_mul]
  have hle := Finset.sum_le_sum hpt2
  have hEW : ∑ e ∈ t.edges, (if ∀ z ∈ t.ends e, z ∈ W then 1 else 0) =
      (t.edges.filter (fun e => ∀ z ∈ t.ends e, z ∈ W)).card := (Finset.card_filter _ _).symm
  have hcc := short_card_compEdges t (t.verts \ B) v
  have hWc : t.toM.compVerts (t.verts \ B) v = W := rfl
  rw [hWc] at hcc
  rw [hcc]
  omega

-- proof of `short_size_bound` by claude-haiku (fallback, compile round 2)
open Classical in
/-- The size bound of (d) without the `max`.
Proof idea: `|T'| = |R| + |D|` (`Finset.card_filter_add_card_filter_not` or
`Finset.filter_card_add_filter_neg_card_eq_card`), `short_size_R_card`,
`short_size_D_card`; then `6|T'| ≤ 4p + 5|E(T')|`, which is the claim; `linarith`/`omega`
after casting. -/
theorem short_size_bound (B : Finset V) {t : ShortState V E} (hwf : t.WF)
    (hred : Reduced B t) {v : V} (hv : v ∈ t.verts \ B) :
    ((t.outComp B v).card : ℤ) ≤
      4 * ((t.toM.edgesBetween (t.outComp B v) B).card : ℤ) +
        5 * (((t.toM.compEdges (t.verts \ B) v).card : ℤ) - (t.outComp B v).card + 1) - 5 := by
  have hsplit : ((t.outComp B v).filter (fun x => 3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b)).card +
      ((t.outComp B v).filter (fun x => ¬ (3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b))).card =
      (t.outComp B v).card :=
    Finset.card_filter_add_card_filter_not _
  have hsplitZ : ((((t.outComp B v).filter (fun x => 3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b)).card : ℕ) : ℤ) +
      ((((t.outComp B v).filter (fun x => ¬ (3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b))).card : ℕ) : ℤ) =
      ((t.outComp B v).card : ℤ) := by
    exact_mod_cast hsplit
  have hR := short_size_R_card B hwf hred v
  have hD := short_size_D_card B hwf hred hv
  have hDZ : (2 : ℤ) *
      ((((t.outComp B v).filter (fun x => ¬ (3 ≤ t.deg x ∨ ∃ b ∈ B, t.Adj x b))).card : ℕ) : ℤ) ≤
      ((t.toM.compEdges (t.verts \ B) v).card : ℤ) := by
    exact_mod_cast hD
  linarith

/-! ### The targets -/

namespace Proved

section OfSet

variable {E' : Type*} [Fintype E'] (G : MGraph V E') (U : Finset V)

variable [DecidableEq E']

/-- `ofSet G U` is well formed. -/
theorem ofSet_wf : (ofSet G U).WF := by
  intro e he x hx
  exact (MGraph.inPi_zero_mono_mem_edgesIn G).mp he x hx

/-- `ofSet G U` has the components of `G[X]` for `X ⊆ U`. -/
theorem ofSet_compVerts {X : Finset V} (hX : X ⊆ U) (v : V) :
    (ofSet G U).toM.compVerts X v = G.compVerts X v := by
  unfold MGraph.compVerts
  rw [short_ofSet_adj G U hX]

/-- `ofSet G U` has the edge multisets `E_G(X, Y)` for `X, Y ⊆ U`. -/
theorem ofSet_edgesBetween_card {X Y : Finset V} (hX : X ⊆ U) (hY : Y ⊆ U) :
    ((ofSet G U).toM.edgesBetween X Y).card = (G.edgesBetween X Y).card := by
  rw [short_card_edgesBetween]
  have h := short_ofSet_card_filter G U (fun z => ∃ x ∈ X, ∃ y ∈ Y, z = s(x, y)) (by
    rintro e ⟨x, hx, y, hy, hxy⟩
    refine (MGraph.inPi_zero_mono_mem_edgesIn G).mpr (fun w hw => ?_)
    rw [hxy, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hX hx
    · exact hY hy)
  convert h using 2
  all_goals (try unfold MGraph.edgesBetween)
  all_goals (ext; simp)

/-- `ofSet G U[X] ∈ Π_r` iff `G[X] ∈ Π_r`, for `X ⊆ U`. -/
theorem ofSet_inPi (r : ℕ) {X : Finset V} (hX : X ⊆ U) :
    (ofSet G U).toM.InPi r X ↔ G.InPi r X := by
  unfold MGraph.InPi
  simp only [short_ofSet_compEdges_card G U hX, Proved.ofSet_compVerts G U hX]

/-- `ex(ofSet G U[X]) = ex(G[X])`, for `X ⊆ U`. -/
theorem ofSet_excess {X : Finset V} (hX : X ⊆ U) :
    (ofSet G U).toM.excess X = G.excess X := by
  unfold MGraph.excess MGraph.numComp
  rw [short_ofSet_edgesIn_card G U hX, short_ofSet_adj G U hX]

end OfSet

/-- A shortening step keeps the state well formed. -/
theorem ShortStep.wf {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t)
    (hs : s.WF) : t.WF := by
  exact short_step_wf h hs

/-- A shortening step never removes a vertex of `B`. -/
theorem ShortStep.subset {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t)
    (hB : B ⊆ s.verts) : B ⊆ t.verts := by
  exact short_step_subset h hB

/-- A shortening step only removes vertices. -/
theorem ShortStep.verts_subset {B : Finset V} {s t : ShortState V E} (h : ShortStep B s t) :
    t.verts ⊆ s.verts := by
  exact short_step_verts_subset h

/-- Applying the rules exhaustively terminates: every state reaches a
reduced state (each step removes at least one vertex). -/
theorem exists_reduced (B : Finset V) (s : ShortState V E) :
    ∃ t, Relation.ReflTransGen (ShortStep B) s t ∧ Reduced B t := by
  induction hn : s.verts.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hred : Reduced B s
    · exact ⟨s, Relation.ReflTransGen.refl, hred⟩
    · unfold Reduced at hred
      simp only [not_forall, not_not] at hred
      obtain ⟨t, ht⟩ := hred
      obtain ⟨u, hu, hured⟩ := ih t.verts.card (hn ▸ short_step_card_lt ht) t rfl
      exact ⟨u, Relation.ReflTransGen.head ht hu, hured⟩

/-- `lem:shortening`(a), first part: `Ĥ - B ∈ Π_r`. -/
theorem shortening_pi (r : ℕ) (B : Finset V) {s t : ShortState V E} (hwf : s.WF)
    (hB : B ⊆ s.verts) (hpi : s.toM.InPi r (s.verts \ B))
    (hst : Relation.ReflTransGen (ShortStep B) s t) :
    t.toM.InPi r (t.verts \ B) := by
  exact (short_multi_inv r B hst hwf hB hpi).2.2

/-- `lem:shortening`(a), second part: each outside component of `Ĥ` has at
most as many attachment edges as some outside component of `H`. -/
theorem shortening_att (r : ℕ) (B : Finset V) {s t : ShortState V E} (hwf : s.WF)
    (hB : B ⊆ s.verts) (hpi : s.toM.InPi r (s.verts \ B))
    (hst : Relation.ReflTransGen (ShortStep B) s t) :
    ∀ v ∈ t.verts \ B, ∃ w ∈ s.verts \ B,
      (t.toM.edgesBetween (t.outComp B v) B).card ≤
        (s.toM.edgesBetween (s.outComp B w) B).card := by
  intro v hv
  refine ⟨v, mem_sdiff.mpr ⟨short_multi_verts_subset B hst (mem_sdiff.mp hv).1,
    (mem_sdiff.mp hv).2⟩, short_multi_att B hst v hv⟩

/-- `lem:shortening`(b), first sentence: if `Ĥ - S ∈ Π_r` then
`H - S ∈ Π_r`. (Stated for every `S ⊆ V`; vertices of `S` outside `V(Ĥ)`
only shrink `H - S`.) -/
theorem shortening_lift_pi (r : ℕ) (B : Finset V) {s t : ShortState V E} (hwf : s.WF)
    (hB : B ⊆ s.verts) (hpi : s.toM.InPi r (s.verts \ B))
    (hst : Relation.ReflTransGen (ShortStep B) s t) (S : Finset V)
    (hS : t.toM.InPi r (t.verts \ S)) :
    s.toM.InPi r (s.verts \ S) := by
  exact short_multi_lift_pi r B hst hwf hB hpi S hS

/-- `lem:shortening`(b), second sentence: if `H - B` is a forest, then
`ex(H - S) = ex(Ĥ - S)` for every `S ⊆ V(Ĥ)`. -/
theorem shortening_lift_excess (B : Finset V) {s t : ShortState V E} (hwf : s.WF)
    (hB : B ⊆ s.verts) (hforest : s.toM.InPi 0 (s.verts \ B))
    (hst : Relation.ReflTransGen (ShortStep B) s t) (S : Finset V) (hSt : S ⊆ t.verts) :
    s.toM.excess (s.verts \ S) = t.toM.excess (t.verts \ S) := by
  exact short_multi_lift_excess B hst hwf hB hforest S hSt

/-- `lem:shortening`(c): for every `S` there is `Ŝ ⊆ V(Ĥ)` with
`|Ŝ| ≤ |S|`, `Ĥ - Ŝ ∈ Π_r` if `H - S ∈ Π_r`, and
`ex(Ĥ - Ŝ) ≤ ex(H - S)`. -/
theorem shortening_project (r : ℕ) (B : Finset V) {s t : ShortState V E} (hwf : s.WF)
    (hB : B ⊆ s.verts) (hpi : s.toM.InPi r (s.verts \ B))
    (hst : Relation.ReflTransGen (ShortStep B) s t) (S : Finset V) :
    ∃ Shat ⊆ t.verts, Shat.card ≤ S.card ∧
      (s.toM.InPi r (s.verts \ S) → t.toM.InPi r (t.verts \ Shat)) ∧
      t.toM.excess (t.verts \ Shat) ≤ s.toM.excess (s.verts \ S) := by
  exact short_multi_project r B hst S

/-- `lem:shortening`(d): in a reduced well-formed state, an outside
component `T'` (the component of `Ĥ - B` containing `v`) with
`p = |E(T', B)|` attachment edges and excess `e = |E(T')| - |V(T')| + 1`
has `p ≥ 1` and at most `max(1, 4p + 5e - 5)` vertices. (The final
arithmetic is `shortening_count` in `SubexpDeletion.Statements`.) -/
theorem shortening_size (B : Finset V) {t : ShortState V E} (hwf : t.WF)
    (hred : Reduced B t) (v : V) (hv : v ∈ t.verts \ B) :
    1 ≤ (t.toM.edgesBetween (t.outComp B v) B).card ∧
      ((t.outComp B v).card : ℤ) ≤
        max 1 (4 * ((t.toM.edgesBetween (t.outComp B v) B).card : ℤ) +
          5 * (((t.toM.compEdges (t.verts \ B) v).card : ℤ) - (t.outComp B v).card + 1) - 5) := by
  exact ⟨short_size_p_pos B hred hv, le_max_of_le_right (short_size_bound B hwf hred hv)⟩

end Proved

end ShortState

end SubexpDeletion
