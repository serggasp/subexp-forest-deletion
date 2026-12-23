module

-- Proof of `SubexpDeletion.MGraph.sampling_sum` produced by claude-opus (fallback, compile round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.MGraph.sampling_sum`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

lemma ss_cross {α : Type*} (H : SimpleGraph α) (W : Finset α) (w u : α) (hw : w ∈ W)
    (hu : u ∉ W) (h : H.Reachable w u) : ∃ x y, x ∈ W ∧ y ∉ W ∧ H.Adj x y := by
  obtain ⟨p⟩ := h
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (↑W : Set α) (Finset.mem_coe.mpr hw)
    (fun h => hu (Finset.mem_coe.mp h))
  exact ⟨d.toProd.1, d.toProd.2, Finset.mem_coe.mp h1, fun h => h2 (Finset.mem_coe.mpr h), d.adj⟩

lemma ss_mem_edgesIn {X : Finset V} {e : E} :
    e ∈ G.edgesIn X ↔ ∀ u ∈ G.ends e, u ∈ X := by
  classical
  unfold edgesIn
  simp

lemma ss_mem_compVerts {X : Finset V} {v w : V} :
    w ∈ G.compVerts X v ↔ w ∈ X ∧ (G.adjGraph X).Reachable v w := by
  classical
  unfold compVerts
  exact Finset.mem_filter

lemma ss_mem_compEdges {X : Finset V} {v : V} {e : E} :
    e ∈ G.compEdges X v ↔ e ∈ G.edgesIn X ∧ ∀ w ∈ G.ends e, w ∈ G.compVerts X v := by
  classical
  unfold compEdges
  exact Finset.mem_filter

lemma ss_edge_closed (X : Finset V) (v : V) (e : E) (he : e ∈ G.edgesIn X)
    (w : V) (hw : w ∈ G.ends e) (hwC : w ∈ G.compVerts X v) : e ∈ G.compEdges X v := by
  rw [ss_mem_compEdges]
  refine ⟨he, fun w' hw' => ?_⟩
  have hX := (ss_mem_edgesIn G).mp he
  rw [ss_mem_compVerts] at hwC ⊢
  refine ⟨hX w' hw', ?_⟩
  by_cases h : w = w'
  · subst h
    exact hwC.2
  · have hadj : (G.adjGraph X).Adj w w' := by
      show w ∈ X ∧ w' ∈ X ∧ w ≠ w' ∧ ∃ e, G.ends e = s(w, w')
      exact ⟨hX w hw, hX w' hw', h, e, (Sym2.mem_and_mem_iff h).mp ⟨hw, hw'⟩⟩
    exact hwC.2.trans hadj.reachable

open Classical in
lemma ss_K (X : Finset V) (v : V) : ∀ n : ℕ, ∀ W : Finset V, W ⊆ G.compVerts X v →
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
      ((ss_mem_compVerts G).mp hwC).2.symm.trans ((ss_mem_compVerts G).mp hu.1).2
    obtain ⟨x, y, hxW, hyW, hadj⟩ := ss_cross (G.adjGraph X) W w u hw hu.2 hreach
    have hadj' : x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ∃ e, G.ends e = s(x, y) := hadj
    obtain ⟨hxX, hyX, -, e, he⟩ := hadj'
    have hxC : x ∈ G.compVerts X v := hWC hxW
    have hyC : y ∈ G.compVerts X v :=
      (ss_mem_compVerts G).mpr ⟨hyX, ((ss_mem_compVerts G).mp hxC).2.trans hadj.reachable⟩
    have heIn : e ∈ G.edgesIn X := by
      refine (ss_mem_edgesIn G).mpr (fun z hz => ?_)
      rw [he, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hxX
      · exact hyX
    have heC : e ∈ G.compEdges X v :=
      ss_edge_closed G X v e heIn x (by rw [he]; exact Sym2.mem_mk_left x y) hxC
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

lemma ss_mem_edgesBetween {X Y : Finset V} {e : E} :
    e ∈ G.edgesBetween X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(x, y) := by
  unfold edgesBetween
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma ss_tree (X : Finset V) (hc : ∀ u ∈ X, ∀ v ∈ X, (G.adjGraph X).Reachable u v) :
    X.card ≤ (G.edgesIn X).card + 1 := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have hC : G.compVerts X v = X := by
    ext w
    rw [ss_mem_compVerts]
    exact ⟨fun h => h.1, fun hw => ⟨hw, hc v hv w hw⟩⟩
  have hK := ss_K G X v _ {v} (by rw [hC]; exact Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v) rfl
  have h1 := hK.trans (Finset.card_filter_le _ _)
  rw [hC] at h1
  have h2 : G.compEdges X v ⊆ G.edgesIn X := fun e he => ((ss_mem_compEdges G).mp he).1
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv)
  rw [Finset.card_singleton] at h4
  omega


open Classical in
lemma ss_count (X : Finset V) : ∀ n : ℕ, ∀ W : Finset V, W ⊆ X → (X \ W).card = n →
    (X \ W).card + (W.image (G.adjGraph X).connectedComponentMk).card ≤
      ((G.edgesIn X).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ W)).card + G.numComp X := by
  intro n
  induction n with
  | zero =>
    intro W hW hn
    have h1 : (W.image (G.adjGraph X).connectedComponentMk).card ≤ G.numComp X := by
      unfold numComp
      exact Finset.card_le_card (Finset.image_subset_image hW)
    omega
  | succ n ih =>
    intro W hW hn
    have hne : (X \ W).Nonempty := by
      rw [← Finset.card_pos, hn]; exact Nat.succ_pos n
    obtain ⟨u, hu⟩ := hne
    rw [Finset.mem_sdiff] at hu
    by_cases hr : ∃ w ∈ W, (G.adjGraph X).Reachable w u
    · obtain ⟨w, hw, hwu⟩ := hr
      obtain ⟨x, y, hxW, hyW, hadj⟩ := ss_cross (G.adjGraph X) W w u hw hu.2 hwu
      have hadj' : x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ∃ e, G.ends e = s(x, y) := hadj
      obtain ⟨hxX, hyX, -, e, he⟩ := hadj'
      have heIn : e ∈ G.edgesIn X := by
        refine (ss_mem_edgesIn G).mpr (fun z hz => ?_)
        rw [he, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hxX
        · exact hyX
      have hc : (insert y W).image (G.adjGraph X).connectedComponentMk =
          W.image (G.adjGraph X).connectedComponentMk := by
        rw [Finset.image_insert]
        apply Finset.insert_eq_of_mem
        rw [Finset.mem_image]
        exact ⟨x, hxW, SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable⟩
      have hcard : (X \ insert y W).card = n := by
        have := Finset.card_erase_of_mem (s := X \ W) (Finset.mem_sdiff.mpr ⟨hyX, hyW⟩)
        rw [Finset.sdiff_insert]
        omega
      have ih' := ih (insert y W) (Finset.insert_subset hyX hW) hcard
      have hsub : insert e ((G.edgesIn X).filter
          (fun e => ¬ ∀ w ∈ G.ends e, w ∈ insert y W)) ⊆
          (G.edgesIn X).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ W) := by
        intro f hf
        rw [Finset.mem_insert] at hf
        rw [Finset.mem_filter]
        rcases hf with hf | hf
        · rw [hf]
          refine ⟨heIn, fun hall => hyW (hall y ?_)⟩
          rw [he]; exact Sym2.mem_mk_right x y
        · rw [Finset.mem_filter] at hf
          exact ⟨hf.1, fun hall => hf.2 (fun z hz => Finset.mem_insert_of_mem (hall z hz))⟩
      have hnot : e ∉ (G.edgesIn X).filter
          (fun e => ¬ ∀ w ∈ G.ends e, w ∈ insert y W) := by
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
      rw [hc] at ih'
      omega
    · push_neg at hr
      have hc : ((insert u W).image (G.adjGraph X).connectedComponentMk).card =
          (W.image (G.adjGraph X).connectedComponentMk).card + 1 := by
        rw [Finset.image_insert]
        apply Finset.card_insert_of_notMem
        rw [Finset.mem_image]
        rintro ⟨w, hw, hwu⟩
        exact hr w hw (SimpleGraph.ConnectedComponent.eq.mp hwu)
      have hcard : (X \ insert u W).card = n := by
        have := Finset.card_erase_of_mem (s := X \ W) (Finset.mem_sdiff.mpr ⟨hu.1, hu.2⟩)
        rw [Finset.sdiff_insert]
        omega
      have ih' := ih (insert u W) (Finset.insert_subset hu.1 hW) hcard
      have hsub : (G.edgesIn X).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ insert u W) ⊆
          (G.edgesIn X).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ W) := by
        intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨hf.1, fun hall => hf.2 (fun z hz => Finset.mem_insert_of_mem (hall z hz))⟩
      have hle := Finset.card_le_card hsub
      omega

open Classical in
lemma ss_nullity (X Y : Finset V) (hY : Y ⊆ X) (F : Finset E) (hF : F ⊆ G.edgesIn X)
    (hFY : ∀ e ∈ F, ∀ w ∈ G.ends e, w ∈ Y) :
    F.card + X.card ≤ Y.card + (G.edgesIn X).card + G.numComp X := by
  have h1 := ss_count G X _ Y hY rfl
  have h2 := Finset.card_sdiff_add_card_eq_card hY
  have hdj : Disjoint F ((G.edgesIn X).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ Y)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_filter] at he'
    exact he'.2 (hFY e he)
  have h3 := Finset.card_union_of_disjoint hdj
  have h4 : (F ∪ (G.edgesIn X).filter (fun e => ¬ ∀ w ∈ G.ends e, w ∈ Y)).card ≤
      (G.edgesIn X).card :=
    Finset.card_le_card (Finset.union_subset hF (Finset.filter_subset _ _))
  omega

open Classical in
lemma ss_main {m : ℕ} (A S : Finset V) (W : Fin m → Finset V)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i'))
    (hA : ∀ i, Disjoint (W i) A)
    (hconn : ∀ i, ∀ u ∈ W i, ∀ v ∈ W i, (G.adjGraph (W i)).Reachable u v)
    (J : Finset (Fin m)) (hJ : ∀ i ∈ J, Disjoint (W i) S) :
    ∑ i ∈ J, (G.edgesBetween (W i) (A \ S)).card + (univ \ S).card ≤ J.card + (A \ S).card +
      (G.edgesIn (univ \ S)).card + G.numComp (univ \ S) := by
  classical
  have hPprop : ∀ i, ∀ e ∈ G.edgesBetween (W i) (A \ S) ∪ G.edgesIn (W i),
      (∃ x ∈ W i, x ∈ G.ends e) ∧ ∀ u ∈ G.ends e, u ∈ W i ∨ u ∈ A \ S := by
    intro i e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨x, hx, y, hy, hxy⟩ := (ss_mem_edgesBetween G).mp h
      refine ⟨⟨x, hx, by rw [hxy]; exact Sym2.mem_mk_left x y⟩, fun u hu => ?_⟩
      rw [hxy, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy
    · have hall := (ss_mem_edgesIn G).mp h
      exact ⟨⟨(G.ends e).out.1, hall _ (Sym2.out_fst_mem (G.ends e)),
        Sym2.out_fst_mem (G.ends e)⟩, fun u hu => Or.inl (hall u hu)⟩
  have hPdisj : (↑J : Set (Fin m)).PairwiseDisjoint
      (fun i => G.edgesBetween (W i) (A \ S) ∪ G.edgesIn (W i)) := by
    intro i _ j _ hij
    change Disjoint (G.edgesBetween (W i) (A \ S) ∪ G.edgesIn (W i))
      (G.edgesBetween (W j) (A \ S) ∪ G.edgesIn (W j))
    refine Finset.disjoint_left.mpr fun e hi hj => ?_
    obtain ⟨⟨x, hx, hxe⟩, -⟩ := hPprop i e hi
    rcases (hPprop j e hj).2 x hxe with h | h
    · exact Finset.disjoint_left.mp (hdisj i j hij) hx h
    · exact Finset.disjoint_left.mp (hA i) hx (Finset.mem_sdiff.mp h).1
  have hcardP : ∀ i, (G.edgesBetween (W i) (A \ S) ∪ G.edgesIn (W i)).card =
      (G.edgesBetween (W i) (A \ S)).card + (G.edgesIn (W i)).card := by
    intro i
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 => ?_)
    obtain ⟨x, hx, y, hy, hxy⟩ := (ss_mem_edgesBetween G).mp h1
    have := (ss_mem_edgesIn G).mp h2 y (by rw [hxy]; exact Sym2.mem_mk_right x y)
    exact Finset.disjoint_left.mp (hA i) this (Finset.mem_sdiff.mp hy).1
  have hFcard : (J.biUnion (fun i => G.edgesBetween (W i) (A \ S) ∪ G.edgesIn (W i))).card =
      ∑ i ∈ J, ((G.edgesBetween (W i) (A \ S)).card + (G.edgesIn (W i)).card) := by
    rw [Finset.card_biUnion hPdisj]
    exact Finset.sum_congr rfl fun i _ => hcardP i
  have hFsub : J.biUnion (fun i => G.edgesBetween (W i) (A \ S) ∪ G.edgesIn (W i)) ⊆
      G.edgesIn (univ \ S) := by
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    refine (ss_mem_edgesIn G).mpr fun u hu => ?_
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (hPprop i e he).2 u hu with h | h
    · exact Finset.disjoint_left.mp (hJ i hi) h
    · exact (Finset.mem_sdiff.mp h).2
  have hYsub : J.biUnion W ∪ (A \ S) ⊆ univ \ S := by
    intro w hw
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hJ i hi) h
    · exact (Finset.mem_sdiff.mp h).2
  have hH := ss_nullity G (univ \ S) (J.biUnion W ∪ (A \ S)) hYsub _ hFsub (by
    intro e he w hwe
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    rcases (hPprop i e he).2 w hwe with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
    · exact Finset.mem_union_right _ h)
  have h3 := (Finset.card_union_le (J.biUnion W) (A \ S)).trans
    (Nat.add_le_add_right Finset.card_biUnion_le _)
  have h4 : ∑ i ∈ J, (W i).card ≤ ∑ i ∈ J, ((G.edgesIn (W i)).card + 1) :=
    Finset.sum_le_sum fun i _ => ss_tree G (W i) (hconn i)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h4
  rw [Finset.sum_add_distrib] at hFcard
  omega












open Classical in
/-- `lem:sampling`, first inequality. `H = G` (the whole multigraph),
`W i` pairwise disjoint, disjoint from `A`, each inducing a connected
subgraph; `J` is the set of indices `i` with `W i` disjoint from `S`, and
`b i = |E(W i, A \ S)|`. Then `Σ_{i ∈ J} b i ≤ |J| + |A \ S| + ex(H - S)`. -/
theorem sampling_sum {m : ℕ} (A S : Finset V) (W : Fin m → Finset V)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i'))
    (hA : ∀ i, Disjoint (W i) A)
    (hconn : ∀ i, ∀ u ∈ W i, ∀ v ∈ W i, (G.adjGraph (W i)).Reachable u v) :
    ((∑ i ∈ univ.filter (fun i => Disjoint (W i) S),
        (G.edgesBetween (W i) (A \ S)).card : ℕ) : ℤ) ≤
      ((univ.filter (fun i => Disjoint (W i) S)).card : ℤ) + (A \ S).card +
        G.excess (univ \ S) := by
  have h := ss_main G A S W hdisj hA hconn (univ.filter (fun i => Disjoint (W i) S))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  unfold excess
  have h' := (Nat.cast_le (α := ℤ)).mpr h
  push_cast at h' ⊢
  linarith


end MGraph







end SubexpDeletion

#print axioms SubexpDeletion.MGraph.sampling_sum
