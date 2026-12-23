module

-- Proof of `SubexpDeletion.MGraph.markers_exists` produced by claude-haiku (fallback, compile round 1);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.MGraph.markers_exists`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)




open Classical in
lemma numComp_le_of_meets (X M : Finset V) (hMX : M ⊆ X) (hM : G.MeetsAllComps X M) :
    G.numComp X ≤ M.card := by
  unfold numComp
  calc (X.image (G.adjGraph X).connectedComponentMk).card
        ≤ (M.image (G.adjGraph X).connectedComponentMk).card := by
          apply Finset.card_le_card
          intro c hc
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨w, hw, hr⟩ := hM v hv
          exact Finset.mem_image.mpr ⟨w, hw, SimpleGraph.ConnectedComponent.eq.2 hr.symm⟩
    _ ≤ M.card := Finset.card_image_le

open Classical in
lemma rep_exists (X : Finset V) :
    ∃ R ⊆ X, R.card = G.numComp X ∧
      ∀ v ∈ X, ∃ w ∈ R, (G.adjGraph X).Reachable v w := by
  unfold numComp
  have hmem : ∀ p : {c // c ∈ X.image (G.adjGraph X).connectedComponentMk},
      ∃ v, v ∈ X ∧ (G.adjGraph X).connectedComponentMk v = p.1 := by
    intro p
    exact Finset.mem_image.mp p.2
  choose g hgX hg using hmem
  refine ⟨(X.image (G.adjGraph X).connectedComponentMk).attach.image g, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact hgX p
  · rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro p _ q _ hpq
    apply Subtype.ext
    exact ((hg p).symm.trans (congrArg (G.adjGraph X).connectedComponentMk hpq)).trans (hg q)
  · intro v hv
    let p : {c // c ∈ X.image (G.adjGraph X).connectedComponentMk} :=
      ⟨(G.adjGraph X).connectedComponentMk v, Finset.mem_image_of_mem _ hv⟩
    refine ⟨g p, Finset.mem_image_of_mem g (Finset.mem_attach _ p), ?_⟩
    exact SimpleGraph.ConnectedComponent.eq.1 (hg p).symm

/-- `lem:markers`, second sentence. A set `M ⊆ X` meeting every component
of `H = G[X]` with `|M| + |E(H)| = |V(H)| + j` exists iff
`ex(H) ≤ j ≤ |E(H)|`. -/
theorem markers_exists (X : Finset V) (j : ℕ) :
    (∃ M ⊆ X, G.MeetsAllComps X M ∧ M.card + (G.edgesIn X).card = X.card + j) ↔
      G.excess X ≤ j ∧ j ≤ (G.edgesIn X).card := by
  constructor
  · rintro ⟨M, hMX, hMeet, hcard⟩
    have hc := G.numComp_le_of_meets X M hMX hMeet
    have hMle : M.card ≤ X.card := Finset.card_le_card hMX
    unfold excess
    omega
  · rintro ⟨hex, hje⟩
    unfold excess at hex
    obtain ⟨R, hRX, hRcard, hRcov⟩ := G.rep_exists X
    obtain ⟨M, hRM, hMX, hMcard⟩ :=
      Finset.exists_subsuperset_card_eq hRX
        (show R.card ≤ X.card + j - (G.edgesIn X).card by omega)
        (show X.card + j - (G.edgesIn X).card ≤ X.card by omega)
    refine ⟨M, hMX, ?_, ?_⟩
    · intro v hv
      obtain ⟨w, hw, hr⟩ := hRcov v hv
      exact ⟨w, hRM hw, hr⟩
    · omega



end MGraph







end SubexpDeletion

#print axioms SubexpDeletion.MGraph.markers_exists
