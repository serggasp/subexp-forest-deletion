module

public import SubexpDeletion.Basic

@[expose] public section

/-!
# Forest facts about `MGraph.InPi 0`

`G.InPi 0 X` says that `G[X]` is a forest: every component `C` of `G[X]`
satisfies `|E(C)| + 1 ≤ |V(C)|` (loops and parallel edges count as edges).
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

-- proof of `inPi_zero_empty` by claude-haiku (fallback, compile round 1)
/-- The empty induced subgraph is a forest (the condition is vacuous). -/
theorem inPi_zero_empty : G.InPi 0 ∅ := by
  intro v hv
  simp at hv

lemma inPi_zero_mono_cross {α : Type*} (H : SimpleGraph α) (W : Finset α) (w u : α) (hw : w ∈ W)
    (hu : u ∉ W) (h : H.Reachable w u) : ∃ x y, x ∈ W ∧ y ∉ W ∧ H.Adj x y := by
  obtain ⟨p⟩ := h
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (↑W : Set α) (Finset.mem_coe.mpr hw)
    (fun h => hu (Finset.mem_coe.mp h))
  exact ⟨d.toProd.1, d.toProd.2, Finset.mem_coe.mp h1, fun h => h2 (Finset.mem_coe.mpr h), d.adj⟩

lemma inPi_zero_mono_mem_edgesIn {X : Finset V} {e : E} :
    e ∈ G.edgesIn X ↔ ∀ u ∈ G.ends e, u ∈ X := by
  classical
  unfold edgesIn
  simp

lemma inPi_zero_mono_mem_compVerts {X : Finset V} {v w : V} :
    w ∈ G.compVerts X v ↔ w ∈ X ∧ (G.adjGraph X).Reachable v w := by
  classical
  unfold compVerts
  exact Finset.mem_filter

lemma inPi_zero_mono_mem_compEdges {X : Finset V} {v : V} {e : E} :
    e ∈ G.compEdges X v ↔ e ∈ G.edgesIn X ∧ ∀ w ∈ G.ends e, w ∈ G.compVerts X v := by
  classical
  unfold compEdges
  exact Finset.mem_filter

lemma inPi_zero_mono_edge_closed (X : Finset V) (v : V) (e : E) (he : e ∈ G.edgesIn X)
    (w : V) (hw : w ∈ G.ends e) (hwC : w ∈ G.compVerts X v) : e ∈ G.compEdges X v := by
  rw [inPi_zero_mono_mem_compEdges]
  refine ⟨he, fun w' hw' => ?_⟩
  have hX := (inPi_zero_mono_mem_edgesIn G).mp he
  rw [inPi_zero_mono_mem_compVerts] at hwC ⊢
  refine ⟨hX w' hw', ?_⟩
  by_cases h : w = w'
  · subst h
    exact hwC.2
  · have hadj : (G.adjGraph X).Adj w w' := by
      show w ∈ X ∧ w' ∈ X ∧ w ≠ w' ∧ ∃ e, G.ends e = s(w, w')
      exact ⟨hX w hw, hX w' hw', h, e, (Sym2.mem_and_mem_iff h).mp ⟨hw, hw'⟩⟩
    exact hwC.2.trans hadj.reachable

open Classical in
lemma inPi_zero_mono_K (X : Finset V) (v : V) : ∀ n : ℕ, ∀ W : Finset V, W ⊆ G.compVerts X v →
    W.Nonempty → (G.compVerts X v \ W).card = n →
    n ≤ ((G.compEdges X v).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ W)).card := by
  classical
  intro n
  induction n with
  | zero => intros; exact Nat.zero_le _
  | succ n ih =>
    intro W hWC hWne hcard
    have hne : (G.compVerts X v \ W).Nonempty := by
      rw [← Finset.card_pos, hcard]; exact Nat.succ_pos n
    obtain ⟨u, hu⟩ := hne
    obtain ⟨w, hw⟩ := hWne
    rw [Finset.mem_sdiff] at hu
    have hwC := hWC hw
    have hreach : (G.adjGraph X).Reachable w u :=
      ((inPi_zero_mono_mem_compVerts G).mp hwC).2.symm.trans ((inPi_zero_mono_mem_compVerts G).mp hu.1).2
    obtain ⟨x, y, hxW, hyW, hadj⟩ := inPi_zero_mono_cross (G.adjGraph X) W w u hw hu.2 hreach
    have hadj' : x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ∃ e, G.ends e = s(x, y) := hadj
    obtain ⟨hxX, hyX, -, e, he⟩ := hadj'
    have hxC : x ∈ G.compVerts X v := hWC hxW
    have hyC : y ∈ G.compVerts X v :=
      (inPi_zero_mono_mem_compVerts G).mpr ⟨hyX, ((inPi_zero_mono_mem_compVerts G).mp hxC).2.trans hadj.reachable⟩
    have heIn : e ∈ G.edgesIn X := by
      refine (inPi_zero_mono_mem_edgesIn G).mpr (fun z hz => ?_)
      rw [he, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hxX
      · exact hyX
    have heC : e ∈ G.compEdges X v :=
      inPi_zero_mono_edge_closed G X v e heIn x (by rw [he]; exact Sym2.mem_mk_left x y) hxC
    have ih' := ih (insert y W) (Finset.insert_subset hyC hWC) ⟨y, Finset.mem_insert_self y W⟩
      (by
        have := Finset.card_erase_of_mem (s := G.compVerts X v \ W)
          (Finset.mem_sdiff.mpr ⟨hyC, hyW⟩)
        rw [Finset.sdiff_insert]
        omega)
    have hsub : insert e ((G.compEdges X v).filter
        (fun e => ¬ ∀ w ∈ G.ends e, w ∈ insert y W)) ⊆
        (G.compEdges X v).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ W) := by
      intro f hf
      rw [Finset.mem_insert] at hf
      rw [Finset.mem_filter]
      rcases hf with hf | hf
      · rw [hf]
        refine ⟨heC, fun hall => hyW (hall y ?_)⟩
        rw [he]; exact Sym2.mem_mk_right x y
      · rw [Finset.mem_filter] at hf
        exact ⟨hf.1, fun hall => hf.2 (fun z hz => Finset.mem_insert_of_mem (hall z hz))⟩
    have hnot : e ∉ (G.compEdges X v).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ insert y W) := by
      rw [Finset.mem_filter]
      rintro ⟨-, h⟩
      apply h
      intro z hz
      rw [he, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_of_mem hxW
      · exact Finset.mem_insert_self _ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega

open Classical in
lemma inPi_zero_mono_main {X Y : Finset V} (hX : G.InPi 0 X) (hYX : Y ⊆ X) :
    G.InPi 0 Y := by
  intro v hv
  have hle : G.adjGraph Y ≤ G.adjGraph X := fun a b h => ⟨hYX h.1, hYX h.2.1, h.2.2⟩
  have hCD : G.compVerts Y v ⊆ G.compVerts X v := by
    intro w hw
    rw [inPi_zero_mono_mem_compVerts] at hw ⊢
    exact ⟨hYX hw.1, hw.2.mono hle⟩
  have hvC : v ∈ G.compVerts Y v :=
    (inPi_zero_mono_mem_compVerts G).mpr ⟨hv, SimpleGraph.Reachable.refl v⟩
  have hK := inPi_zero_mono_K G X v _ (G.compVerts Y v) hCD ⟨v, hvC⟩ rfl
  have hFsub : G.compEdges Y v ⊆ G.compEdges X v := by
    intro e he
    rw [inPi_zero_mono_mem_compEdges] at he ⊢
    exact ⟨(inPi_zero_mono_mem_edgesIn G).mpr
      (fun u hu => hYX (((inPi_zero_mono_mem_edgesIn G).mp he.1) u hu)),
      fun w hw => hCD (he.2 w hw)⟩
  have hdj : Disjoint (G.compEdges Y v) ((G.compEdges X v).filter
      (fun e => ¬ ∀ w ∈ G.ends e, w ∈ G.compVerts Y v)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_filter] at he'
    exact he'.2 ((inPi_zero_mono_mem_compEdges G).mp he).2
  have h3 := Finset.card_union_of_disjoint hdj
  have h4 := Finset.card_le_card (Finset.union_subset hFsub (Finset.filter_subset
    (fun e => ¬ ∀ w ∈ G.ends e, w ∈ G.compVerts Y v) (G.compEdges X v)))
  have h5 := Finset.card_sdiff_add_card_eq_card hCD
  have h6 := hX v (hYX hv)
  simp only [add_zero] at h6 ⊢
  omega

-- proof of `inPi_zero_mono` by claude-opus (fallback, compile round 2)
/-- Heredity: an induced subgraph of a forest is a forest. Mathematically,
`G[X]` is a forest iff it has no cycle (a loop or two parallel edges count as
cycles), and a cycle of `G[Y]` is a cycle of `G[X]`. In terms of the
definition: a component `C` of `G[Y]` lies inside a component `D` of `G[X]`;
a connected multigraph with `|E| + 1 ≤ |V|` is a tree, and a connected
subgraph of a tree is a tree. -/
theorem inPi_zero_mono {X Y : Finset V} (hX : G.InPi 0 X) (hYX : Y ⊆ X) :
    G.InPi 0 Y := by
  exact inPi_zero_mono_main G hX hYX

-- proof of `not_mem_of_loop` by claude-haiku (fallback, compile round 1)
/-- A vertex with a loop cannot lie in a forest: otherwise `G[{v}]` (a
forest by heredity) has the component `{v}` with at least one edge, and
`1 + 1 ≤ 1` fails. -/
theorem not_mem_of_loop {X : Finset V} (hX : G.InPi 0 X) {e : E} {v : V}
    (he : G.ends e = s(v, v)) : v ∉ X := by
  intro hv
  have hsub : ({v} : Finset V) ⊆ X := Finset.singleton_subset_iff.mpr hv
  have h1 : G.InPi 0 ({v} : Finset V) := inPi_zero_mono G hX hsub
  have hvmem : v ∈ ({v} : Finset V) := Finset.mem_singleton_self v
  have h2 := h1 v hvmem
  have hvC : v ∈ G.compVerts {v} v :=
    (inPi_zero_mono_mem_compVerts G).mpr ⟨hvmem, SimpleGraph.Reachable.refl v⟩
  have heIn : e ∈ G.edgesIn {v} := by
    refine (inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => ?_)
    rw [he, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl <;> exact hvmem
  have hem : e ∈ G.compEdges {v} v :=
    inPi_zero_mono_edge_closed G {v} v e heIn v (by rw [he]; exact Sym2.mem_mk_left v v) hvC
  have hsubv : G.compVerts {v} v ⊆ ({v} : Finset V) :=
    fun w hw => ((inPi_zero_mono_mem_compVerts G).mp hw).1
  have h3 := Finset.card_le_card hsubv
  rw [Finset.card_singleton] at h3
  have h4 : 0 < (G.compEdges {v} v).card := Finset.card_pos.mpr ⟨e, hem⟩
  omega

lemma inPi_zero_insert_pendant_closed {Y : Finset V} (P : V → Prop)
    (hP : ∀ a b, P a → (G.adjGraph Y).Adj a b → P b) {a b : V}
    (ha : P a) (h : (G.adjGraph Y).Reachable a b) : P b := by
  obtain ⟨p⟩ := h
  have key : ∀ (c d : V) (q : (G.adjGraph Y).Walk c d), P c → P d := by
    intro c d q
    induction q with
    | nil => exact fun hc => hc
    | cons hadj _ ih => exact fun hc => ih (hP _ _ hc hadj)
  exact key a b p ha

lemma inPi_zero_insert_pendant_X {X : Finset V} {v : V} (hX : G.InPi 0 X) (hv : v ∉ X)
    (hdeg : ∀ e ∈ G.edgesIn (insert v X), ∀ e' ∈ G.edgesIn (insert v X),
      v ∈ G.ends e → v ∈ G.ends e' → e = e' ∧ ¬ (G.ends e).IsDiag)
    {w : V} (hw : w ∈ X) :
    (G.compEdges (insert v X) w).card + 1 ≤ (G.compVerts (insert v X) w).card := by
  classical
  have hle : G.adjGraph X ≤ G.adjGraph (insert v X) :=
    fun a b h => ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩
  have hC_sub : ∀ z, z ∈ G.compVerts X w → z ∈ X := fun z hz =>
    ((inPi_zero_mono_mem_compVerts G).mp hz).1
  have hwC : w ∈ G.compVerts X w :=
    (inPi_zero_mono_mem_compVerts G).mpr ⟨hw, SimpleGraph.Reachable.refl w⟩
  have hvC : v ∉ G.compVerts X w := fun h => hv (hC_sub v h)
  have hX' := hX w hw
  have hXadj : ∀ a b, a ∈ G.compVerts X w → (G.adjGraph (insert v X)).Adj a b → b ≠ v →
      b ∈ G.compVerts X w := by
    intro a b ha hab hbv
    have hbX : b ∈ X := (Finset.mem_insert.mp hab.2.1).resolve_left hbv
    have hadj : (G.adjGraph X).Adj a b := ⟨hC_sub a ha, hbX, hab.2.2.1, hab.2.2.2⟩
    exact (inPi_zero_mono_mem_compVerts G).mpr
      ⟨hbX, ((inPi_zero_mono_mem_compVerts G).mp ha).2.trans hadj.reachable⟩
  by_cases hB : ∃ a, a ∈ G.compVerts X w ∧ (G.adjGraph (insert v X)).Adj a v
  · obtain ⟨x, hxC, hxv⟩ := hB
    obtain ⟨e, he⟩ := hxv.2.2.2
    have hxX : x ∈ X := hC_sub x hxC
    have hveE : v ∈ G.ends e := by rw [he]; exact Sym2.mem_mk_right x v
    have heY : e ∈ G.edgesIn (insert v X) := by
      refine (inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => ?_)
      rw [he, Sym2.mem_iff] at hu
      rcases hu with hu | hu
      · rw [hu]; exact Finset.mem_insert_of_mem hxX
      · rw [hu]; exact Finset.mem_insert_self _ _
    have hP : ∀ a b, (a = v ∨ a ∈ G.compVerts X w) → (G.adjGraph (insert v X)).Adj a b →
        (b = v ∨ b ∈ G.compVerts X w) := by
      intro a b ha hab
      by_cases hbv : b = v
      · exact Or.inl hbv
      · right
        rcases ha with hav | haC
        · rw [hav] at hab
          obtain ⟨f, hf⟩ := hab.2.2.2
          have hfY : f ∈ G.edgesIn (insert v X) := by
            refine (inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => ?_)
            rw [hf, Sym2.mem_iff] at hu
            rcases hu with hu | hu
            · rw [hu]; exact hab.1
            · rw [hu]; exact hab.2.1
          have hfe : e = f := (hdeg e heY f hfY hveE (by rw [hf]; exact Sym2.mem_mk_left v b)).1
          have hh : s(x, v) = s(v, b) := by rw [← he, hfe, hf]
          rcases Sym2.eq_iff.mp hh with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hv (by rw [← h1]; exact hxX)).elim
          · rw [← h1]; exact hxC
        · exact hXadj a b haC hab hbv
    have hcl : ∀ z, z ∈ G.compVerts (insert v X) w → (z = v ∨ z ∈ G.compVerts X w) := fun z hz =>
      inPi_zero_insert_pendant_closed G (fun z => z = v ∨ z ∈ G.compVerts X w) hP (Or.inr hwC)
        ((inPi_zero_mono_mem_compVerts G).mp hz).2
    have hVsub : insert v (G.compVerts X w) ⊆ G.compVerts (insert v X) w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzv | hzC
      · rw [hzv]
        refine (inPi_zero_mono_mem_compVerts G).mpr ⟨Finset.mem_insert_self v X, ?_⟩
        exact (((inPi_zero_mono_mem_compVerts G).mp hxC).2.mono hle).trans hxv.reachable
      · exact (inPi_zero_mono_mem_compVerts G).mpr
          ⟨Finset.mem_insert_of_mem (hC_sub z hzC), ((inPi_zero_mono_mem_compVerts G).mp hzC).2.mono hle⟩
    have hcardV : (G.compVerts X w).card + 1 ≤ (G.compVerts (insert v X) w).card := by
      have := Finset.card_le_card hVsub
      rw [Finset.card_insert_of_notMem hvC] at this
      exact this
    have hFsub : G.compEdges (insert v X) w ⊆ insert e (G.compEdges X w) := by
      intro f hf
      obtain ⟨hfY, hfV⟩ := (inPi_zero_mono_mem_compEdges G).mp hf
      by_cases hvf : v ∈ G.ends f
      · exact Finset.mem_insert.mpr (Or.inl (hdeg e heY f hfY hveE hvf).1.symm)
      · refine Finset.mem_insert_of_mem ((inPi_zero_mono_mem_compEdges G).mpr ⟨?_, ?_⟩)
        · refine (inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => ?_)
          have huY := (inPi_zero_mono_mem_edgesIn G).mp hfY u hu
          rcases Finset.mem_insert.mp huY with huv | huX
          · exact (hvf (by rw [← huv]; exact hu)).elim
          · exact huX
        · intro z hz
          rcases hcl z (hfV z hz) with hzv | hzC
          · exact (hvf (by rw [← hzv]; exact hz)).elim
          · exact hzC
    have hcardE := Finset.card_le_card hFsub
    have hcardE' := Finset.card_insert_le e (G.compEdges X w)
    omega
  · have hA : ∀ a, a ∈ G.compVerts X w → ¬ (G.adjGraph (insert v X)).Adj a v :=
      fun a ha h => hB ⟨a, ha, h⟩
    have hP2 : ∀ a b, a ∈ G.compVerts X w → (G.adjGraph (insert v X)).Adj a b →
        b ∈ G.compVerts X w := by
      intro a b ha hab
      by_cases hbv : b = v
      · exact (hA a ha (by rw [hbv] at hab; exact hab)).elim
      · exact hXadj a b ha hab hbv
    have hsubC' : ∀ z, z ∈ G.compVerts (insert v X) w → z ∈ G.compVerts X w := fun z hz =>
      inPi_zero_insert_pendant_closed G (fun z => z ∈ G.compVerts X w) hP2 hwC
        ((inPi_zero_mono_mem_compVerts G).mp hz).2
    have hVsub : G.compVerts X w ⊆ G.compVerts (insert v X) w := fun z hz =>
      (inPi_zero_mono_mem_compVerts G).mpr
        ⟨Finset.mem_insert_of_mem (hC_sub z hz), ((inPi_zero_mono_mem_compVerts G).mp hz).2.mono hle⟩
    have hcardV := Finset.card_le_card hVsub
    have hFsub : G.compEdges (insert v X) w ⊆ G.compEdges X w := by
      intro f hf
      obtain ⟨hfY, hfV⟩ := (inPi_zero_mono_mem_compEdges G).mp hf
      exact (inPi_zero_mono_mem_compEdges G).mpr
        ⟨(inPi_zero_mono_mem_edgesIn G).mpr (fun u hu => hC_sub u (hsubC' u (hfV u hu))),
          fun z hz => hsubC' z (hfV z hz)⟩
    have hcardE := Finset.card_le_card hFsub
    omega

-- proof of `inPi_zero_insert_pendant` by claude-haiku (fallback, compile round 2)
/-- Adding a pendant or isolated vertex keeps a forest a forest: if `v ∉ X`
and at most one edge of `G[X ∪ {v}]` is incident to `v`, and that edge is
not a loop, then `G[X ∪ {v}]` is a forest. (If there is no such edge, `{v}`
is a new component with no edges; otherwise the component of the other end
gains one vertex and one edge.) -/
theorem inPi_zero_insert_pendant {X : Finset V} {v : V} (hX : G.InPi 0 X) (hv : v ∉ X)
    (hdeg : ∀ e ∈ G.edgesIn (insert v X), ∀ e' ∈ G.edgesIn (insert v X),
      v ∈ G.ends e → v ∈ G.ends e' → e = e' ∧ ¬ (G.ends e).IsDiag) :
    G.InPi 0 (insert v X) := by
  classical
  intro w hw
  rcases Finset.mem_insert.mp hw with hwv | hwX
  · rw [hwv]
    by_cases hN : ∃ x, (G.adjGraph (insert v X)).Adj v x
    · obtain ⟨x, hvx⟩ := hN
      have hxX : x ∈ X :=
        (Finset.mem_insert.mp hvx.2.1).resolve_left (fun h => hvx.2.2.1 h.symm)
      have hCV : G.compVerts (insert v X) v = G.compVerts (insert v X) x := by
        unfold compVerts
        apply Finset.filter_congr
        intro z _
        exact ⟨fun h => hvx.reachable.symm.trans h, fun h => hvx.reachable.trans h⟩
      have hCE : G.compEdges (insert v X) v = G.compEdges (insert v X) x := by
        unfold compEdges
        rw [hCV]
      have key := inPi_zero_insert_pendant_X G hX hv hdeg hxX
      rw [hCE, hCV]
      omega
    · have hP : ∀ a b, a = v → (G.adjGraph (insert v X)).Adj a b → b = v := by
        intro a b ha hab
        exact (hN ⟨b, by rw [ha] at hab; exact hab⟩).elim
      have hvmem : v ∈ G.compVerts (insert v X) v :=
        (inPi_zero_mono_mem_compVerts G).mpr
          ⟨Finset.mem_insert_self v X, SimpleGraph.Reachable.refl v⟩
      have hsub : ∀ z, z ∈ G.compVerts (insert v X) v → z = v := fun z hz =>
        inPi_zero_insert_pendant_closed G (fun z => z = v) hP rfl
          ((inPi_zero_mono_mem_compVerts G).mp hz).2
      have hkey : ∀ s : Sym2 V, (∀ z ∈ s, z = v) → v ∈ s ∧ s.IsDiag := by
        intro s
        refine Sym2.ind (f := fun s => (∀ z ∈ s, z = v) → v ∈ s ∧ s.IsDiag) (fun a b => ?_) s
        intro h
        have ha : a = v := h a (Sym2.mem_mk_left a b)
        have hb : b = v := h b (Sym2.mem_mk_right a b)
        exact ⟨by rw [ha]; exact Sym2.mem_mk_left v b, Sym2.mk_isDiag_iff.mpr (ha.trans hb.symm)⟩
      have hF : G.compEdges (insert v X) v = ∅ := by
        ext f
        simp only [Finset.notMem_empty, iff_false]
        intro hf
        obtain ⟨hfY, hfV⟩ := (inPi_zero_mono_mem_compEdges G).mp hf
        have hall : ∀ z ∈ G.ends f, z = v := fun z hz => hsub z (hfV z hz)
        obtain ⟨hvf, hdiag⟩ := hkey (G.ends f) hall
        exact (hdeg f hfY f hfY hvf hvf).2 hdiag
      rw [hF]
      have hpos : 0 < (G.compVerts (insert v X) v).card := Finset.card_pos.mpr ⟨v, hvmem⟩
      simp only [Finset.card_empty]
      omega
  · have := inPi_zero_insert_pendant_X G hX hv hdeg hwX
    omega

end MGraph

end SubexpDeletion
