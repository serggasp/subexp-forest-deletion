module

-- Proof of `SubexpDeletion.MGraph.orientation` produced by claude-opus (fallback, compile round 2);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.MGraph.orientation`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)


lemma orient_cross {α : Type*} (H : SimpleGraph α) (W : Finset α) (w u : α) (hw : w ∈ W)
    (hu : u ∉ W) (h : H.Reachable w u) : ∃ x y, x ∈ W ∧ y ∉ W ∧ H.Adj x y := by
  obtain ⟨p⟩ := h
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (↑W : Set α) (Finset.mem_coe.mpr hw)
    (fun h => hu (Finset.mem_coe.mp h))
  exact ⟨d.toProd.1, d.toProd.2, Finset.mem_coe.mp h1, fun h => h2 (Finset.mem_coe.mpr h), d.adj⟩

lemma orient_mem_edgesIn {X : Finset V} {e : E} :
    e ∈ G.edgesIn X ↔ ∀ u ∈ G.ends e, u ∈ X := by
  classical
  unfold edgesIn
  simp

lemma orient_mem_compVerts {X : Finset V} {v w : V} :
    w ∈ G.compVerts X v ↔ w ∈ X ∧ (G.adjGraph X).Reachable v w := by
  classical
  unfold compVerts
  exact Finset.mem_filter

lemma orient_mem_compEdges {X : Finset V} {v : V} {e : E} :
    e ∈ G.compEdges X v ↔ e ∈ G.edgesIn X ∧ ∀ w ∈ G.ends e, w ∈ G.compVerts X v := by
  classical
  unfold compEdges
  exact Finset.mem_filter

lemma orient_edge_closed (X : Finset V) (v : V) (e : E) (he : e ∈ G.edgesIn X)
    (w : V) (hw : w ∈ G.ends e) (hwC : w ∈ G.compVerts X v) : e ∈ G.compEdges X v := by
  rw [orient_mem_compEdges]
  refine ⟨he, fun w' hw' => ?_⟩
  have hX := (orient_mem_edgesIn G).mp he
  rw [orient_mem_compVerts] at hwC ⊢
  refine ⟨hX w' hw', ?_⟩
  by_cases h : w = w'
  · subst h
    exact hwC.2
  · have hadj : (G.adjGraph X).Adj w w' := by
      show w ∈ X ∧ w' ∈ X ∧ w ≠ w' ∧ ∃ e, G.ends e = s(w, w')
      exact ⟨hX w hw, hX w' hw', h, e, (Sym2.mem_and_mem_iff h).mp ⟨hw, hw'⟩⟩
    exact hwC.2.trans hadj.reachable

open Classical in
lemma orient_K (X : Finset V) (v : V) : ∀ n : ℕ, ∀ W : Finset V, W ⊆ G.compVerts X v →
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
      ((orient_mem_compVerts G).mp hwC).2.symm.trans ((orient_mem_compVerts G).mp hu.1).2
    obtain ⟨x, y, hxW, hyW, hadj⟩ := orient_cross (G.adjGraph X) W w u hw hu.2 hreach
    have hadj' : x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ∃ e, G.ends e = s(x, y) := hadj
    obtain ⟨hxX, hyX, -, e, he⟩ := hadj'
    have hxC : x ∈ G.compVerts X v := hWC hxW
    have hyC : y ∈ G.compVerts X v :=
      (orient_mem_compVerts G).mpr ⟨hyX, ((orient_mem_compVerts G).mp hxC).2.trans hadj.reachable⟩
    have heIn : e ∈ G.edgesIn X := by
      refine (orient_mem_edgesIn G).mpr (fun z hz => ?_)
      rw [he, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hxX
      · exact hyX
    have heC : e ∈ G.compEdges X v :=
      orient_edge_closed G X v e heIn x (by rw [he]; exact Sym2.mem_mk_left x y) hxC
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
lemma orient_hall (X : Finset V) (hpi : G.InPi 1 X) : ∀ n : ℕ, ∀ F : Finset E, F.card = n →
    F ⊆ G.edgesIn X → F.card ≤ (X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e)).card := by
  classical
  unfold InPi at hpi
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hFn hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
    · simp
    have he0X := hF he0
    obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e0 := ⟨_, Sym2.out_fst_mem _⟩
    have hvX : v ∈ X := (orient_mem_edgesIn G).mp he0X v hv
    have hvC : v ∈ G.compVerts X v :=
      (orient_mem_compVerts G).mpr ⟨hvX, SimpleGraph.Reachable.refl v⟩
    have he0C : e0 ∈ G.compEdges X v := orient_edge_closed G X v e0 he0X v hv hvC
    have hvW : v ∈ X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e) :=
      Finset.mem_filter.mpr ⟨hvX, e0, he0, hv⟩
    have hK := orient_K G X v _ (X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e) ∩ G.compVerts X v)
      Finset.inter_subset_right ⟨v, Finset.mem_inter.mpr ⟨hvW, hvC⟩⟩ rfl
    have hsplitE := Finset.card_filter_add_card_filter_not (s := G.compEdges X v)
      (fun e => ∀ w ∈ G.ends e, w ∈ X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e) ∩ G.compVerts X v)
    beta_reduce at hsplitE
    have hFC : F.filter (fun e => e ∈ G.compEdges X v) ⊆ (G.compEdges X v).filter
        (fun e => ∀ w ∈ G.ends e,
          w ∈ X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e) ∩ G.compVerts X v) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_filter]
      refine ⟨he.2, fun w hw => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨(orient_mem_edgesIn G).mp (hF he.1) w hw, e, he.1, hw⟩,
        ((orient_mem_compEdges G).mp he.2).2 w hw⟩⟩
    have h1 := Finset.card_le_card hFC
    have hInPi := hpi v hvX
    have hCsplit := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_right : X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e) ∩ G.compVerts X v
        ⊆ G.compVerts X v)
    have hsplitF := Finset.card_filter_add_card_filter_not (s := F) (fun e => e ∈ G.compEdges X v)
    beta_reduce at hsplitF
    have hFCpos : 0 < (F.filter (fun e => e ∈ G.compEdges X v)).card :=
      Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0, he0C⟩⟩
    have hR := ih _ (by omega) (F.filter (fun e => ¬ e ∈ G.compEdges X v)) rfl
      ((Finset.filter_subset _ _).trans hF)
    have hRsub : X.filter (fun w => ∃ e ∈ F.filter (fun e => ¬ e ∈ G.compEdges X v), w ∈ G.ends e)
        ⊆ X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e) \ G.compVerts X v := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwX, e, he, hwe⟩ := hw
      rw [Finset.mem_filter] at he
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨⟨hwX, e, he.1, hwe⟩, fun hwC => he.2 ?_⟩
      exact orient_edge_closed G X v e (hF he.1) w hwe hwC
    have hWsplit := Finset.card_sdiff_add_card_inter
      (X.filter (fun w => ∃ e ∈ F, w ∈ G.ends e)) (G.compVerts X v)
    have h2 := Finset.card_le_card hRsub
    omega

/-- `lem:orientation`. `G[X]` is a pseudoforest iff its edges can be
oriented so that every vertex has out-degree at most one. `outEnd e` is
the end that edge `e` is oriented out of; for a loop it is its unique
vertex, so a loop is an out-edge of its vertex. -/
theorem orientation (X : Finset V) :
    G.InPi 1 X ↔
      ∃ outEnd : E → V, (∀ e ∈ G.edgesIn X, outEnd e ∈ G.ends e) ∧
        ∀ v ∈ X, ((G.edgesIn X).filter (fun e => outEnd e = v)).card ≤ 1 := by
  classical
  constructor
  · intro hpi
    have hall : ∀ s : Finset {e // e ∈ G.edgesIn X},
        s.card ≤ (s.biUnion (fun e : {e // e ∈ G.edgesIn X} =>
          X.filter (fun w => w ∈ G.ends e.1))).card := by
      intro s
      have h1 := orient_hall G X hpi _ (s.map (Function.Embedding.subtype _)) rfl (by
        intro e he
        rw [Finset.mem_map] at he
        obtain ⟨a, -, rfl⟩ := he
        exact a.2)
      rw [Finset.card_map] at h1
      refine h1.trans (Finset.card_le_card ?_)
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwX, e, he, hwe⟩ := hw
      rw [Finset.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      rw [Finset.mem_biUnion]
      exact ⟨a, ha, Finset.mem_filter.mpr ⟨hwX, hwe⟩⟩
    obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun e : {e // e ∈ G.edgesIn X} => X.filter (fun w => w ∈ G.ends e.1))).mp hall
    refine ⟨fun e => if h : e ∈ G.edgesIn X then f ⟨e, h⟩ else (Quot.out (G.ends e)).1, ?_, ?_⟩
    · intro e he
      simp only [dif_pos he]
      exact (Finset.mem_filter.mp (hft ⟨e, he⟩)).2
    · intro v _
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      simp only [dif_pos ha1] at ha2
      simp only [dif_pos hb1] at hb2
      exact congrArg Subtype.val (hfinj (ha2.trans hb2.symm))
  · rintro ⟨outEnd, hout, hdeg⟩
    unfold InPi
    intro v hv
    have key : (G.compEdges X v).card ≤ 1 * (G.compVerts X v).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := outEnd) ?_ 1 ?_
      · intro e he
        have he' := (orient_mem_compEdges G).mp he
        exact he'.2 _ (hout e he'.1)
      · intro w hw
        refine le_trans (Finset.card_le_card ?_) (hdeg w ((orient_mem_compVerts G).mp hw).1)
        intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨((orient_mem_compEdges G).mp he.1).1, he.2⟩
    omega





end MGraph







end SubexpDeletion

#print axioms SubexpDeletion.MGraph.orientation
