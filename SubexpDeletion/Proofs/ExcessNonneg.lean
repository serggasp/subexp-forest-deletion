module

-- Proof of `SubexpDeletion.MGraph.excess_nonneg` produced by claude-opus (fallback, compile round 4);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.MGraph.excess_nonneg`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

theorem aux_card_le_edges_add_comps {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Nat.card W ≤ Nat.card ↥H.edgeSet + Nat.card H.ConnectedComponent := by
  classical
  let f : Sym2 W → H.ConnectedComponent := fun z => H.connectedComponentMk z.out.1
  have hc : ∀ c : H.ConnectedComponent,
      (univ.filter (fun v => H.connectedComponentMk v = c)).card ≤
        (H.edgeFinset.filter (fun z => f z = c)).card + 1 := by
    intro c
    have h1 := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    have h2 : Nat.card c = (univ.filter (fun v => H.connectedComponentMk v = c)).card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight
        (fun v => by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl))
    have hmem : ∀ z : c.toSimpleGraph.edgeSet,
        z.1.map Subtype.val ∈ H.edgeFinset.filter (fun z => f z = c) := by
      intro z
      rw [mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨c.toSimpleGraph_hom.map_mem_edgeSet z.2, ?_⟩
      obtain ⟨x, -, hx⟩ := Sym2.mem_map.mp (Sym2.out_fst_mem (z.1.map Subtype.val))
      show H.connectedComponentMk (Quot.out (z.1.map Subtype.val)).1 = c
      rw [← hx]
      exact x.2
    have h3 : Nat.card ↥c.toSimpleGraph.edgeSet ≤
        (H.edgeFinset.filter (fun z => f z = c)).card := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective (fun z => ⟨_, hmem z⟩) ?_
      intro a b hab
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab)
    omega
  have e1 : (univ : Finset W).card = ∑ c : H.ConnectedComponent,
      (univ.filter (fun v => H.connectedComponentMk v = c)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have e2 : H.edgeFinset.card = ∑ c : H.ConnectedComponent,
      (H.edgeFinset.filter (fun z => f z = c)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have e3 : ∑ c : H.ConnectedComponent,
      (univ.filter (fun v => H.connectedComponentMk v = c)).card ≤
        ∑ c : H.ConnectedComponent, ((H.edgeFinset.filter (fun z => f z = c)).card + 1) :=
    sum_le_sum (fun c _ => hc c)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← e2, ← e1] at e3
  have k1 : Nat.card W = (univ : Finset W).card := by
    rw [card_univ, Nat.card_eq_fintype_card]
  have k2 : Nat.card ↥H.edgeSet = H.edgeFinset.card :=
    (Nat.card_eq_fintype_card).trans (SimpleGraph.edgeFinset_card).symm
  have k3 : Nat.card H.ConnectedComponent = (univ : Finset H.ConnectedComponent).card := by
    rw [card_univ, Nat.card_eq_fintype_card]
  omega

/-- Excess is non-negative (used to pass from `sampling_sum`, stated in `ℤ`,
to `sampling_prob`, stated in `ℕ`). -/
theorem excess_nonneg (X : Finset V) : 0 ≤ G.excess X := by
  classical
  have key := aux_card_le_edges_add_comps (G.adjGraph X)
  have hex : ∀ z ∈ (G.adjGraph X).edgeSet, ∃ e ∈ G.edgesIn X, G.ends e = z := by
    intro z
    induction z using Sym2.ind
    rename_i u v
    intro hz
    rw [SimpleGraph.mem_edgeSet] at hz
    obtain ⟨hu, hv, -, e, he⟩ := hz
    refine ⟨e, ?_, he⟩
    simp only [edgesIn, mem_filter, mem_univ, true_and]
    intro w hw
    rw [he, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> assumption
  have hE : Nat.card ↥(G.adjGraph X).edgeSet ≤ (G.edgesIn X).card := by
    have hex' : ∀ z : (G.adjGraph X).edgeSet, ∃ e : (G.edgesIn X), G.ends e.1 = z.1 := by
      intro z
      obtain ⟨e, he, h⟩ := hex z.1 z.2
      exact ⟨⟨e, he⟩, h⟩
    choose g hg using hex'
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective g
      (fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab]))
  have hC : Nat.card (G.adjGraph X).ConnectedComponent ≤ G.numComp X + Xᶜ.card := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    have hsub : (univ : Finset (G.adjGraph X).ConnectedComponent) ⊆
        X.image (G.adjGraph X).connectedComponentMk ∪
          Xᶜ.image (G.adjGraph X).connectedComponentMk := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        intro _
        by_cases hv : v ∈ X
        · exact mem_union_left _ (mem_image_of_mem _ hv)
        · exact mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr hv))
    have h1 := card_le_card hsub
    have h2 := card_union_le (X.image (G.adjGraph X).connectedComponentMk)
      (Xᶜ.image (G.adjGraph X).connectedComponentMk)
    have h3 : (Xᶜ.image (G.adjGraph X).connectedComponentMk).card ≤ Xᶜ.card := card_image_le
    have h4 : (X.image (G.adjGraph X).connectedComponentMk).card = G.numComp X := by
      unfold numComp
      try (first | rfl | congr 1 | convert rfl)
    omega
  have hV : Nat.card V = X.card + Xᶜ.card := by
    rw [Nat.card_eq_fintype_card]
    exact (card_add_card_compl X).symm
  have h : X.card ≤ (G.edgesIn X).card + G.numComp X := by omega
  have h' : ((X.card : ℕ) : ℤ) ≤ ((G.edgesIn X).card : ℤ) + (G.numComp X : ℤ) := by
    exact_mod_cast h
  unfold excess
  linarith






end MGraph







end SubexpDeletion

#print axioms SubexpDeletion.MGraph.excess_nonneg
