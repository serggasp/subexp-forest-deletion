module

-- Proof of `SubexpDeletion.MGraph.markers_parity` produced by claude-opus (fallback, compile round 2);
-- statement copied verbatim from the frozen source; checked by a proof-search script (prover_loop.py) of the original private research repository.
public import SubexpDeletion.Basic

@[expose] public section

/-!
# Proof of `SubexpDeletion.MGraph.markers_parity`

The statement is copied verbatim from the frozen statement set of the development
(see the comment above); the proof is accepted only if it compiles without `sorry`.
-/

open Finset

namespace SubexpDeletion

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MGraph V E)

theorem mp_parity_aux {α β : Type*} (S : Finset α) (R : Finset β) (P : α → Prop)
    [DecidablePred P]
    (hA : #(S.filter P) = #R) (g : α → α)
    (hg_mem : ∀ a ∈ S, ¬ P a → g a ∈ S ∧ ¬ P (g a))
    (hg_ne : ∀ a ∈ S, ¬ P a → g a ≠ a) (hg_inv : ∀ a ∈ S, ¬ P a → g (g a) = a) :
    #S % 2 = #R % 2 := by
  have hB : Even #(S.filter (fun a => ¬ P a)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_involution (fun a _ => g a)
      (fun _ _ => show (1 : ZMod 2) + 1 = 0 from by decide) ?_ ?_ ?_
    · intro a ha _
      exact hg_ne a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2
    · intro a ha
      exact Finset.mem_filter.2 (hg_mem a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2)
    · intro a ha
      exact hg_inv a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2
  have key := Finset.card_filter_add_card_filter_not (s := S) P
  obtain ⟨k, hk⟩ := hB
  omega

theorem mp_adj_iff {X : Finset V} {u w : V} :
    (G.adjGraph X).Adj u w ↔ u ∈ X ∧ w ∈ X ∧ u ≠ w ∧ ∃ e, G.ends e = s(u, w) := Iff.rfl

open Classical in
theorem mp_mem_edgesIn {X : Finset V} {e : E} :
    e ∈ G.edgesIn X ↔ ∀ v ∈ G.ends e, v ∈ X := by
  unfold edgesIn
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Classical in
theorem mp_mem_compVerts {X : Finset V} {v w : V} :
    w ∈ G.compVerts X v ↔ w ∈ X ∧ (G.adjGraph X).Reachable v w := by
  unfold compVerts
  exact Finset.mem_filter

open Classical in
theorem mp_ec_adj {X C : Finset V} (hC : G.EdgeClosed X C) {u w : V}
    (h : (G.adjGraph X).Adj u w) : (u ∈ C ↔ w ∈ C) := by
  rw [mp_adj_iff] at h
  obtain ⟨hu, hw, -, e, he⟩ := h
  have he' : e ∈ G.edgesIn X := by
    rw [mp_mem_edgesIn]
    intro v hv
    rw [he, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  exact hC e he' u (by rw [he]; exact Sym2.mem_mk_left u w) w
    (by rw [he]; exact Sym2.mem_mk_right u w)

open Classical in
theorem mp_ec_reach {X C : Finset V} (hC : G.EdgeClosed X C) {u w : V}
    (h : (G.adjGraph X).Reachable u w) : (u ∈ C ↔ w ∈ C) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (G.mp_ec_adj hC hadj).trans ih

open Classical in
theorem mp_ec_of_adj {X C : Finset V}
    (hC : ∀ u w, (G.adjGraph X).Adj u w → (u ∈ C ↔ w ∈ C)) :
    G.EdgeClosed X C := by
  intro e he u hu w hw
  by_cases huw : u = w
  · subst huw; exact Iff.rfl
  · apply hC
    have hX : ∀ v ∈ G.ends e, v ∈ X := (G.mp_mem_edgesIn).1 he
    exact ⟨hX u hu, hX w hw, huw, e, (Sym2.mem_and_mem_iff huw).1 ⟨hu, hw⟩⟩

open Classical in
theorem mp_ec_compVerts (X : Finset V) (v : V) : G.EdgeClosed X (G.compVerts X v) := by
  apply G.mp_ec_of_adj
  intro u w h
  rw [G.mp_mem_compVerts, G.mp_mem_compVerts]
  have h' := h
  rw [mp_adj_iff] at h'
  constructor
  · rintro ⟨-, hr⟩; exact ⟨h'.2.1, hr.trans h.reachable⟩
  · rintro ⟨-, hr⟩; exact ⟨h'.1, hr.trans h.symm.reachable⟩

open Classical in
theorem mp_ec_symmDiff {X C K : Finset V} (hC : G.EdgeClosed X C) (hK : G.EdgeClosed X K) :
    G.EdgeClosed X (symmDiff C K) := by
  intro e he u hu w hw
  have h1 := hC e he u hu w hw
  have h2 := hK e he u hu w hw
  rw [Finset.mem_symmDiff, Finset.mem_symmDiff]
  tauto



open Classical in
/-- `lem:markers`, first sentence. For `H = G[X]`, the number of pairs
`(M, C)` with `M ⊆ C ⊆ X`, `C` a union of components (the 1-class of a
colouring constant on every edge and equal to 1 on `M`), and
`|M| + |E(H)| = |V(H)| + j`, is congruent modulo 2 to the number of sets
`M ⊆ X` of that size meeting every component of `H`. -/
theorem markers_parity (X : Finset V) (j : ℕ) :
    ((X.powerset ×ˢ X.powerset).filter (fun p : Finset V × Finset V =>
        p.1 ⊆ p.2 ∧ G.EdgeClosed X p.2 ∧
          p.1.card + (G.edgesIn X).card = X.card + j)).card % 2 =
      (X.powerset.filter (fun M =>
        G.MeetsAllComps X M ∧ M.card + (G.edgesIn X).card = X.card + j)).card % 2 := by
  classical
  have hex : ∀ M : Finset V, ∃ Kset : Finset V, ¬ G.MeetsAllComps X M →
      (Kset ⊆ X ∧ (∀ w ∈ M, w ∉ Kset) ∧ Kset.Nonempty ∧ G.EdgeClosed X Kset) := by
    intro M
    by_cases hM : G.MeetsAllComps X M
    · exact ⟨∅, fun h => absurd hM h⟩
    · have hM' : ∃ v ∈ X, ∀ w ∈ M, ¬ (G.adjGraph X).Reachable v w := by
        unfold MeetsAllComps at hM
        push_neg at hM
        exact hM
      obtain ⟨v, hvX, hv⟩ := hM'
      refine ⟨G.compVerts X v, fun _ => ⟨?_, ?_, ?_, G.mp_ec_compVerts X v⟩⟩
      · intro w hw; exact (G.mp_mem_compVerts.1 hw).1
      · intro w hw hwK; exact hv w hw (G.mp_mem_compVerts.1 hwK).2
      · exact ⟨v, G.mp_mem_compVerts.2 ⟨hvX, SimpleGraph.Reachable.refl _⟩⟩
  choose K hK using hex
  refine mp_parity_aux _ _ (fun p : Finset V × Finset V => G.MeetsAllComps X p.1) ?_
    (fun p => (p.1, symmDiff p.2 (K p.1))) ?_ ?_ ?_
  · refine Finset.card_bij' (fun p _ => p.1) (fun M _ => (M, X)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp ⊢
      exact ⟨hp.1.1.1, hp.2, hp.1.2.2.2⟩
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hM ⊢
      refine ⟨⟨⟨hM.1, Finset.Subset.refl X⟩, hM.1, ?_, hM.2.2⟩, hM.2.1⟩
      apply G.mp_ec_of_adj
      intro u w h
      rw [mp_adj_iff] at h
      exact ⟨fun _ => h.2.1, fun _ => h.1⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      obtain ⟨⟨⟨_, h2X⟩, hsub, hec, -⟩, hall⟩ := hp
      have h2 : p.2 = X := by
        apply Finset.Subset.antisymm h2X
        intro v hv
        obtain ⟨w, hwM, hvw⟩ := hall v hv
        exact (G.mp_ec_reach hec hvw).2 (hsub hwM)
      exact Prod.ext rfl h2.symm
    · intro M _
      rfl
  · intro p hp hnot
    have hp' := hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp' ⊢
    obtain ⟨⟨h1X, h2X⟩, hsub, hec, hcard⟩ := hp'
    obtain ⟨hKX, hKM, -, hKec⟩ := hK p.1 hnot
    refine ⟨⟨⟨h1X, ?_⟩, ?_, G.mp_ec_symmDiff hec hKec, hcard⟩, hnot⟩
    · intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
      · exact h2X hx
      · exact hKX hx
    · intro x hx
      rw [Finset.mem_symmDiff]
      exact Or.inl ⟨hsub hx, hKM x hx⟩
  · intro p _ hnot h
    have h2 : symmDiff p.2 (K p.1) = p.2 := congrArg Prod.snd h
    rw [symmDiff_eq_left] at h2
    obtain ⟨-, -, hne, -⟩ := hK p.1 hnot
    rw [h2] at hne
    exact absurd hne (by simp)
  · intro p _ _
    show (p.1, symmDiff (symmDiff p.2 (K p.1)) (K p.1)) = p
    exact Prod.ext rfl (symmDiff_symmDiff_cancel_right _ _)




end MGraph







end SubexpDeletion

#print axioms SubexpDeletion.MGraph.markers_parity
