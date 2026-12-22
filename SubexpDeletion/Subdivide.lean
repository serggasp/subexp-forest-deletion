module

public import SubexpDeletion.FVS
public import SubexpDeletion.Forest

@[expose] public section

/-!
# Subdividing every edge, and the FVS correspondence

`H = subdivide G` has the original vertices `Fin.castAdd G.m v` and one new
vertex `Fin.natAdd G.n e` per edge `e`; edge `e` with ends `u, v`
becomes the path `u – w_e – v`. Removing the loop vertices `loopVerts G`
leaves a simple graph, and feedback vertex sets correspond.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

open FVSAlg

namespace Graph

-- proof of `simpleOn_mono` by claude-opus (fallback, compile round 1)
/-- Monotonicity of `SimpleOn`: a smaller induced subgraph of a simple graph
is simple (`edgesIn` is monotone in the vertex set). -/
theorem simpleOn_mono {G : Graph} {U V : Finset (Fin G.n)} (h : G.SimpleOn U)
    (hVU : V ⊆ U) : G.SimpleOn V := by
  obtain ⟨h1, h2⟩ := h
  have hsub : ∀ e ∈ G.toM.edgesIn V, e ∈ G.toM.edgesIn U := fun e he =>
    (MGraph.inPi_zero_mono_mem_edgesIn G.toM).mpr
      (fun u hu => hVU ((MGraph.inPi_zero_mono_mem_edgesIn G.toM).mp he u hu))
  exact ⟨fun e he => h1 e (hsub e he),
    fun e he e' he' hee' => h2 e (hsub e he) e' (hsub e' he') hee'⟩

-- proof of `isFVSOn_mono` by claude-haiku (fallback, compile round 1)
/-- Heredity of feedback vertex sets: if `S` is an FVS of `G[U]` and `V ⊆ U`
then `S ∩ V` is an FVS of `G[V]`, since `V \ (S ∩ V) ⊆ U \ S` and forests are
hereditary (`MGraph.inPi_zero_mono`). -/
theorem isFVSOn_mono {G : Graph} {U V S : Finset (Fin G.n)} (h : G.IsFVSOn U S)
    (hVU : V ⊆ U) : G.IsFVSOn V (S ∩ V) := by
  unfold Graph.IsFVSOn at h ⊢
  obtain ⟨-, hF⟩ := h
  have hsub : V \ (S ∩ V) ⊆ U \ S := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter] at hx
    rw [Finset.mem_sdiff]
    exact ⟨hVU hx.1, fun hxS => hx.2 ⟨hxS, hx.1⟩⟩
  exact ⟨Finset.inter_subset_right, SubexpDeletion.MGraph.inPi_zero_mono G.toM hF hsub⟩

-- proof of `isFVSOn_univ_sdiff` by claude-haiku (fallback, compile round 2)
/-- If `T` is an FVS of the whole graph and `D ⊆ T`, then `T \ D` is an FVS of
`G[univ \ D]`: `(univ \ D) \ (T \ D) = univ \ T`. -/
theorem isFVSOn_univ_sdiff {H : Graph} {T D : Finset (Fin H.n)} (hT : H.IsFVS T)
    (hD : D ⊆ T) : H.IsFVSOn (univ \ D) (T \ D) := by
  unfold Graph.IsFVS at hT
  unfold Graph.IsFVSOn at hT ⊢
  obtain ⟨-, hF⟩ := hT
  have hsub : T \ D ⊆ univ \ D := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  have heq : (univ \ D) \ (T \ D) = univ \ T := by
    ext x
    constructor
    · intro hx
      have h1 := Finset.mem_sdiff.mp hx
      have h2 := Finset.mem_sdiff.mp h1.1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        fun hxT => h1.2 (Finset.mem_sdiff.mpr ⟨hxT, h2.2⟩)⟩
    · intro hx
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      have hxD : x ∉ D := fun h => hxT (hD h)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxD⟩,
        fun h => hxT (Finset.mem_sdiff.mp h).1⟩
  exact ⟨hsub, by rw [heq]; exact hF⟩

end Graph

open Classical in
/-- The vertex set of the subdivision of `G[X]` inside `subdivide G`: the
copies of the vertices of `X` and the subdivision vertices of the edges of
`G[X]`. -/
noncomputable def subVerts (G : Graph) (X : Finset (Fin G.n)) : Finset (Fin (G.n + G.m)) :=
  X.image (Fin.castAdd G.m) ∪ (G.toM.edgesIn X).image (Fin.natAdd G.n)

theorem subdivide_simpleOn_even (G : Graph) (j : Fin (2 * G.m)) (e : Fin G.m)
    (he : e.val = j.val / 2) (h : j.val % 2 = 0) :
    (subdivide G).ends j = s(Fin.castAdd G.m (G.ends e).out.1, Fin.natAdd G.n e) := by
  have hE : (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin G.m) = e := Fin.ext he.symm
  rw [← hE]
  unfold subdivide
  dsimp only
  rw [if_pos h]
  all_goals rfl

theorem subdivide_simpleOn_odd (G : Graph) (j : Fin (2 * G.m)) (e : Fin G.m)
    (he : e.val = j.val / 2) (h : j.val % 2 = 1) :
    (subdivide G).ends j = s(Fin.natAdd G.n e, Fin.castAdd G.m (G.ends e).out.2) := by
  have hE : (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin G.m) = e := Fin.ext he.symm
  rw [← hE]
  unfold subdivide
  dsimp only
  rw [if_neg (show ¬ (j.val % 2 = 0) by omega)]
  all_goals rfl

/-- An edge `j` of `subdivide G` with an even (resp. odd) index has the
subdivision vertex of its edge `e` on one side and the first (resp. second)
end of `G.ends e` on the other. -/
theorem subdivide_simpleOn_mixed (G : Graph) (j j' : Fin (2 * G.m)) (e : Fin G.m)
    (hX : ∀ u ∈ (subdivide G).ends j, u ∈ univ \ loopVerts G)
    (he : e.val = j.val / 2) (he' : e.val = j'.val / 2)
    (hpe : j.val % 2 = 0) (hpo : j'.val % 2 = 1)
    (hEq : (subdivide G).ends j = (subdivide G).ends j') : False := by
  have h1 := subdivide_simpleOn_even G j e he hpe
  have h2 := subdivide_simpleOn_odd G j' e he' hpo
  have hq : G.ends e = s((G.ends e).out.1, (G.ends e).out.2) := (Quot.out_eq (G.ends e)).symm
  have hmem : Fin.castAdd G.m (G.ends e).out.1 ∈ (subdivide G).ends j := by
    rw [h1]; exact Sym2.mem_mk_left _ _
  have hnot := (Finset.mem_sdiff.mp (hX _ hmem)).2
  have hEq2 : s(Fin.castAdd G.m (G.ends e).out.1, Fin.natAdd G.n e)
      = s(Fin.natAdd G.n e, Fin.castAdd G.m (G.ends e).out.2) := h1.symm.trans (hEq.trans h2)
  rcases Sym2.eq_iff.mp hEq2 with ⟨h3, -⟩ | ⟨h3, -⟩
  · have hv := congrArg Fin.val h3
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := (G.ends e).out.1.isLt
    omega
  · have hv := congrArg Fin.val h3
    simp only [Fin.val_castAdd] at hv
    have hab : (G.ends e).out.1 = (G.ends e).out.2 := Fin.ext hv
    have hloopEq : G.ends e = s((G.ends e).out.1, (G.ends e).out.1) :=
      hq.trans (by rw [hab])
    have hloopmem : Fin.castAdd G.m (G.ends e).out.1 ∈ loopVerts G := by
      unfold loopVerts
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(G.ends e).out.1, ⟨e, hloopEq⟩, rfl⟩
    exact hnot hloopmem

-- Each edge of `subdivide G` has, for its index `j`, the edge `e` of `G` with
-- `e = j / 2`, and its ends are described according to the parity of `j`.
theorem subdivide_simpleOn_desc (G : Graph) (j : Fin (2 * G.m)) :
    ∃ e : Fin G.m, e.val = j.val / 2 ∧
      ((j.val % 2 = 0 ∧ (subdivide G).ends j = s(Fin.castAdd G.m (G.ends e).out.1, Fin.natAdd G.n e)) ∨
       (j.val % 2 = 1 ∧ (subdivide G).ends j = s(Fin.natAdd G.n e, Fin.castAdd G.m (G.ends e).out.2))) := by
  obtain ⟨e, he⟩ : ∃ e : Fin G.m, e.val = j.val / 2 :=
    ⟨⟨j.val / 2, by have := j.isLt; omega⟩, rfl⟩
  refine ⟨e, he, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · exact Or.inl ⟨h, subdivide_simpleOn_even G j e he h⟩
  · exact Or.inr ⟨h, subdivide_simpleOn_odd G j e he h⟩
theorem subdivide_simpleOn_sym_eq (G : Graph) (j j' : Fin (2 * G.m))
    {s1 s2 : Sym2 (Fin (G.n + G.m))}
    (h1 : (subdivide G).ends j = s1) (h2 : (subdivide G).ends j' = s2)
    (hEq : (subdivide G).ends j = (subdivide G).ends j') : s1 = s2 :=
  h1.symm.trans (hEq.trans h2)

-- proof of `subdivide_simpleOn` by claude-haiku (fallback, compile round 5)
/-- `subdivide G` without the loop vertices is simple: every edge of
`subdivide G` joins an original vertex to a subdivision vertex (so it is not
a loop); edges `2e`, `2e+1` share the subdivision vertex `w_e` only, and they
have different ends unless `e` is a loop, whose end is in `loopVerts G`;
edges of different `e` have different subdivision vertices. -/
theorem subdivide_simpleOn (G : Graph) : (subdivide G).SimpleOn (univ \ loopVerts G) := by
  refine ⟨?_, ?_⟩
  · intro j _ hdiag
    obtain ⟨e, -, hpar⟩ := subdivide_simpleOn_desc G j
    rcases hpar with ⟨-, hj⟩ | ⟨-, hj⟩
    · have hd : (s(Fin.castAdd G.m (G.ends e).out.1, Fin.natAdd G.n e) :
          Sym2 (Fin (G.n + G.m))).IsDiag := by
        rw [← hj]; exact hdiag
      have hv := congrArg Fin.val (Sym2.mk_isDiag_iff.mp hd)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := (G.ends e).out.1.isLt
      omega
    · have hd : (s(Fin.natAdd G.n e, Fin.castAdd G.m (G.ends e).out.2) :
          Sym2 (Fin (G.n + G.m))).IsDiag := by
        rw [← hj]; exact hdiag
      have hv := congrArg Fin.val (Sym2.mk_isDiag_iff.mp hd)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := (G.ends e).out.2.isLt
      omega
  · intro j hj j' hj' hjj'
    have hX : ∀ u ∈ (subdivide G).ends j, u ∈ univ \ loopVerts G :=
      (MGraph.inPi_zero_mono_mem_edgesIn (subdivide G).toM).mp hj
    have hX' : ∀ u ∈ (subdivide G).ends j', u ∈ univ \ loopVerts G :=
      (MGraph.inPi_zero_mono_mem_edgesIn (subdivide G).toM).mp hj'
    obtain ⟨e, he, hpar⟩ := subdivide_simpleOn_desc G j
    obtain ⟨e', he', hpar'⟩ := subdivide_simpleOn_desc G j'
    have hee : e.val = e'.val := by
      rcases hpar with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases hpar' with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
        have hE := subdivide_simpleOn_sym_eq G j j' h h' hjj' <;>
        have b1 := (G.ends e).out.1.isLt <;> have b2 := (G.ends e).out.2.isLt <;>
        have b3 := (G.ends e').out.1.isLt <;> have b4 := (G.ends e').out.2.isLt <;>
        rcases Sym2.eq_iff.mp hE with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        have hv3 := congrArg Fin.val h3 <;> have hv4 := congrArg Fin.val h4 <;>
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv3 hv4 <;> omega
    rcases hpar with ⟨hpj, h⟩ | ⟨hpj, h⟩ <;> rcases hpar' with ⟨hpj', h'⟩ | ⟨hpj', h'⟩
    · exact Fin.ext (by omega)
    · exact (subdivide_simpleOn_mixed G j j' e' hX (hee.symm.trans he) he' hpj hpj' hjj').elim
    · exact (subdivide_simpleOn_mixed G j' j e' hX' he' (hee.symm.trans he) hpj' hpj hjj'.symm).elim
    · exact Fin.ext (by omega)

/-- `subdivide G` as an `MGraph` on `Fin (G.n + G.m)` with edges `Fin (2 * G.m)`. -/
noncomputable def subdivide_inPi_subVerts_iff_H (G : Graph) :
    MGraph (Fin (G.n + G.m)) (Fin (2 * G.m)) := (subdivide G).toM

theorem subdivide_inPi_subVerts_iff_ne (G : Graph) (u : Fin G.n) (e : Fin G.m) :
    Fin.castAdd G.m u ≠ Fin.natAdd G.n e := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  have := u.isLt
  omega

theorem subdivide_inPi_subVerts_iff_cinj (G : Graph) {a b : Fin G.n}
    (h : Fin.castAdd G.m a = Fin.castAdd G.m b) : a = b := by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd] at hv
  exact Fin.ext (by omega)

theorem subdivide_inPi_subVerts_iff_ninj (G : Graph) {a b : Fin G.m}
    (h : Fin.natAdd G.n a = Fin.natAdd G.n b) : a = b := by
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd] at hv
  exact Fin.ext (by omega)

theorem subdivide_inPi_subVerts_iff_cinj' (G : Graph) :
    Function.Injective (Fin.castAdd G.m : Fin G.n → Fin (G.n + G.m)) :=
  fun _ _ h => subdivide_inPi_subVerts_iff_cinj G h

theorem subdivide_inPi_subVerts_iff_ninj' (G : Graph) :
    Function.Injective (Fin.natAdd G.n : Fin G.m → Fin (G.n + G.m)) :=
  fun _ _ h => subdivide_inPi_subVerts_iff_ninj G h

theorem subdivide_inPi_subVerts_iff_struct (G : Graph) (j : Fin (2 * G.m)) :
    ∃ a : Fin G.n, ∃ e : Fin G.m, e.val = j.val / 2 ∧
      (subdivide_inPi_subVerts_iff_H G).ends j = s(Fin.castAdd G.m a, Fin.natAdd G.n e) ∧
      a ∈ G.ends e := by
  obtain ⟨e, he, hpar⟩ := subdivide_simpleOn_desc G j
  rcases hpar with ⟨-, hj⟩ | ⟨-, hj⟩
  · exact ⟨(G.ends e).out.1, e, he, hj, Sym2.out_fst_mem _⟩
  · refine ⟨(G.ends e).out.2, e, he, ?_, Sym2.out_snd_mem _⟩
    rw [Sym2.eq_swap]
    exact hj

theorem subdivide_inPi_subVerts_iff_end (G : Graph) (e : Fin G.m) (a : Fin G.n)
    (ha : a ∈ G.ends e) :
    ∃ j : Fin (2 * G.m),
      (subdivide_inPi_subVerts_iff_H G).ends j = s(Fin.castAdd G.m a, Fin.natAdd G.n e) := by
  have hq : G.ends e = s((G.ends e).out.1, (G.ends e).out.2) := (Quot.out_eq (G.ends e)).symm
  have hlt := e.isLt
  rw [hq, Sym2.mem_iff] at ha
  rcases ha with h | h
  · refine ⟨⟨2 * e.val, by omega⟩, ?_⟩
    have key := subdivide_simpleOn_even G ⟨2 * e.val, by omega⟩ e
      (by show e.val = 2 * e.val / 2; omega) (by show 2 * e.val % 2 = 0; omega)
    rw [h]
    exact key
  · refine ⟨⟨2 * e.val + 1, by omega⟩, ?_⟩
    have key := subdivide_simpleOn_odd G ⟨2 * e.val + 1, by omega⟩ e
      (by show e.val = (2 * e.val + 1) / 2; omega) (by show (2 * e.val + 1) % 2 = 1; omega)
    rw [h, Sym2.eq_swap]
    exact key

theorem subdivide_inPi_subVerts_iff_mem_cast (G : Graph) (X : Finset (Fin G.n)) (u : Fin G.n) :
    Fin.castAdd G.m u ∈ subVerts G X ↔ u ∈ X := by
  unfold subVerts
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨e, -, h⟩)
    · rw [← subdivide_inPi_subVerts_iff_cinj G h]
      exact ha
    · exact absurd h.symm (subdivide_inPi_subVerts_iff_ne G u e)
  · intro hu
    exact Or.inl ⟨u, hu, rfl⟩

theorem subdivide_inPi_subVerts_iff_mem_nat (G : Graph) (X : Finset (Fin G.n)) (e : Fin G.m) :
    Fin.natAdd G.n e ∈ subVerts G X ↔ e ∈ G.toM.edgesIn X := by
  unfold subVerts
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, -, h⟩ | ⟨e', he', h⟩)
    · exact absurd h (subdivide_inPi_subVerts_iff_ne G a e)
    · rw [← subdivide_inPi_subVerts_iff_ninj G h]
      exact he'
  · intro he
    exact Or.inr ⟨e, he, rfl⟩

theorem subdivide_inPi_subVerts_iff_adj (G : Graph) (X : Finset (Fin G.n)) (u : Fin G.n)
    (e : Fin G.m) (hu : u ∈ X) (he : e ∈ G.toM.edgesIn X) (hue : u ∈ G.ends e) :
    ((subdivide_inPi_subVerts_iff_H G).adjGraph (subVerts G X)).Adj
      (Fin.castAdd G.m u) (Fin.natAdd G.n e) := by
  obtain ⟨j, hj⟩ := subdivide_inPi_subVerts_iff_end G e u hue
  exact ⟨(subdivide_inPi_subVerts_iff_mem_cast G X u).mpr hu,
    (subdivide_inPi_subVerts_iff_mem_nat G X e).mpr he,
    subdivide_inPi_subVerts_iff_ne G u e, j, hj⟩

theorem subdivide_inPi_subVerts_iff_lift (G : Graph) (X : Finset (Fin G.n)) {a c : Fin G.n}
    (h : (G.toM.adjGraph X).Reachable a c) :
    ((subdivide_inPi_subVerts_iff_H G).adjGraph (subVerts G X)).Reachable
      (Fin.castAdd G.m a) (Fin.castAdd G.m c) := by
  refine MGraph.inPi_zero_insert_pendant_closed G.toM
    (fun z => ((subdivide_inPi_subVerts_iff_H G).adjGraph (subVerts G X)).Reachable
      (Fin.castAdd G.m a) (Fin.castAdd G.m z))
    ?_ (SimpleGraph.Reachable.refl _) h
  intro x y hx hxy
  have hx' : ((subdivide_inPi_subVerts_iff_H G).adjGraph (subVerts G X)).Reachable
      (Fin.castAdd G.m a) (Fin.castAdd G.m x) := hx
  have hxy' : x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ∃ e, G.toM.ends e = s(x, y) := hxy
  obtain ⟨hxX, hyX, -, e, he⟩ := hxy'
  have hue : x ∈ G.ends e := by
    show x ∈ G.toM.ends e
    rw [he]
    exact Sym2.mem_mk_left x y
  have hve : y ∈ G.ends e := by
    show y ∈ G.toM.ends e
    rw [he]
    exact Sym2.mem_mk_right x y
  have heX : e ∈ G.toM.edgesIn X := by
    refine (MGraph.inPi_zero_mono_mem_edgesIn G.toM).mpr (fun w hw => ?_)
    rw [he] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hxX
    · exact hyX
  exact hx'.trans ((subdivide_inPi_subVerts_iff_adj G X x e hxX heX hue).reachable.trans
    (subdivide_inPi_subVerts_iff_adj G X y e hyX heX hve).symm.reachable)

theorem subdivide_inPi_subVerts_iff_closed (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n)
    (x y : Fin (G.n + G.m))
    (hx : (∃ u ∈ G.toM.compVerts X v, Fin.castAdd G.m u = x) ∨
      (∃ e ∈ G.toM.compEdges X v, Fin.natAdd G.n e = x))
    (hadj : ((subdivide_inPi_subVerts_iff_H G).adjGraph (subVerts G X)).Adj x y) :
    (∃ u ∈ G.toM.compVerts X v, Fin.castAdd G.m u = y) ∨
      (∃ e ∈ G.toM.compEdges X v, Fin.natAdd G.n e = y) := by
  have hadj' : x ∈ subVerts G X ∧ y ∈ subVerts G X ∧ x ≠ y ∧
      ∃ j, (subdivide_inPi_subVerts_iff_H G).ends j = s(x, y) := hadj
  obtain ⟨-, hyY, -, j, hj⟩ := hadj'
  obtain ⟨a, e, -, hends, ha⟩ := subdivide_inPi_subVerts_iff_struct G j
  have hs : s(x, y) = s(Fin.castAdd G.m a, Fin.natAdd G.n e) := hj.symm.trans hends
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have haC : a ∈ G.toM.compVerts X v := by
      rcases hx with ⟨u, hu, hux⟩ | ⟨e', -, he'⟩
      · rw [subdivide_inPi_subVerts_iff_cinj G hux] at hu
        exact hu
      · exact absurd he'.symm (subdivide_inPi_subVerts_iff_ne G a e')
    have heX : e ∈ G.toM.edgesIn X := (subdivide_inPi_subVerts_iff_mem_nat G X e).mp hyY
    exact Or.inr ⟨e, MGraph.inPi_zero_mono_edge_closed G.toM X v e heX a ha haC, rfl⟩
  · have heC : e ∈ G.toM.compEdges X v := by
      rcases hx with ⟨u, -, hux⟩ | ⟨e', he', he'x⟩
      · exact absurd hux (subdivide_inPi_subVerts_iff_ne G u e)
      · rw [subdivide_inPi_subVerts_iff_ninj G he'x] at he'
        exact he'
    exact Or.inl ⟨a, ((MGraph.inPi_zero_mono_mem_compEdges G.toM).mp heC).2 a ha, rfl⟩

theorem subdivide_inPi_subVerts_iff_cv_eq (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n)
    (hv : v ∈ X) :
    (subdivide_inPi_subVerts_iff_H G).compVerts (subVerts G X) (Fin.castAdd G.m v) =
      (G.toM.compVerts X v).image (Fin.castAdd G.m) ∪
        (G.toM.compEdges X v).image (Fin.natAdd G.n) := by
  ext x
  rw [MGraph.inPi_zero_mono_mem_compVerts, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨-, hr⟩
    have h0 : (∃ u ∈ G.toM.compVerts X v, Fin.castAdd G.m u = Fin.castAdd G.m v) ∨
        (∃ e ∈ G.toM.compEdges X v, Fin.natAdd G.n e = Fin.castAdd G.m v) :=
      Or.inl ⟨v, (MGraph.inPi_zero_mono_mem_compVerts G.toM).mpr
        ⟨hv, SimpleGraph.Reachable.refl v⟩, rfl⟩
    exact MGraph.inPi_zero_insert_pendant_closed (subdivide_inPi_subVerts_iff_H G)
      (fun x => (∃ u ∈ G.toM.compVerts X v, Fin.castAdd G.m u = x) ∨
        (∃ e ∈ G.toM.compEdges X v, Fin.natAdd G.n e = x))
      (subdivide_inPi_subVerts_iff_closed G X v) h0 hr
  · rintro (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
    · obtain ⟨huX, hur⟩ := (MGraph.inPi_zero_mono_mem_compVerts G.toM).mp hu
      exact ⟨(subdivide_inPi_subVerts_iff_mem_cast G X u).mpr huX,
        subdivide_inPi_subVerts_iff_lift G X hur⟩
    · obtain ⟨heX, hall⟩ := (MGraph.inPi_zero_mono_mem_compEdges G.toM).mp he
      have ha : (G.ends e).out.1 ∈ G.ends e := Sym2.out_fst_mem _
      have haC : (G.ends e).out.1 ∈ G.toM.compVerts X v := hall _ ha
      obtain ⟨haX, har⟩ := (MGraph.inPi_zero_mono_mem_compVerts G.toM).mp haC
      exact ⟨(subdivide_inPi_subVerts_iff_mem_nat G X e).mpr heX,
        (subdivide_inPi_subVerts_iff_lift G X har).trans
          (subdivide_inPi_subVerts_iff_adj G X _ e haX heX ha).reachable⟩

theorem subdivide_inPi_subVerts_iff_cv_card (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n)
    (hv : v ∈ X) :
    ((subdivide_inPi_subVerts_iff_H G).compVerts (subVerts G X) (Fin.castAdd G.m v)).card =
      (G.toM.compVerts X v).card + (G.toM.compEdges X v).card := by
  rw [subdivide_inPi_subVerts_iff_cv_eq G X v hv]
  have hdisj : Disjoint ((G.toM.compVerts X v).image (Fin.castAdd G.m))
      ((G.toM.compEdges X v).image (Fin.natAdd G.n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp hx2
    exact subdivide_inPi_subVerts_iff_ne G a e he.symm
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (subdivide_inPi_subVerts_iff_cinj' G),
    Finset.card_image_of_injective _ (subdivide_inPi_subVerts_iff_ninj' G)]

theorem subdivide_inPi_subVerts_iff_ce_mem (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n)
    (hv : v ∈ X) (j : Fin (2 * G.m)) :
    j ∈ (subdivide_inPi_subVerts_iff_H G).compEdges (subVerts G X) (Fin.castAdd G.m v) ↔
      ∃ e ∈ G.toM.compEdges X v, e.val = j.val / 2 := by
  have hcv := subdivide_inPi_subVerts_iff_cv_eq G X v hv
  obtain ⟨a, e, he, hends, ha⟩ := subdivide_inPi_subVerts_iff_struct G j
  rw [MGraph.inPi_zero_mono_mem_compEdges, MGraph.inPi_zero_mono_mem_edgesIn, hcv]
  constructor
  · rintro ⟨-, hall⟩
    have hw : Fin.natAdd G.n e ∈ (subdivide_inPi_subVerts_iff_H G).ends j := by
      rw [hends]
      exact Sym2.mem_mk_right _ _
    rcases Finset.mem_union.mp (hall _ hw) with h1 | h1
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h1
      exact absurd hc (subdivide_inPi_subVerts_iff_ne G c e)
    · obtain ⟨e', he', hc⟩ := Finset.mem_image.mp h1
      rw [subdivide_inPi_subVerts_iff_ninj G hc] at he'
      exact ⟨e, he', he⟩
  · rintro ⟨e', he', hej⟩
    have hee : e' = e := Fin.ext (by omega)
    rw [hee] at he'
    obtain ⟨heX, hall⟩ := (MGraph.inPi_zero_mono_mem_compEdges G.toM).mp he'
    have haX : a ∈ X := (MGraph.inPi_zero_mono_mem_edgesIn G.toM).mp heX a ha
    have haC : a ∈ G.toM.compVerts X v := hall a ha
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [hends] at hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact (subdivide_inPi_subVerts_iff_mem_cast G X a).mpr haX
      · exact (subdivide_inPi_subVerts_iff_mem_nat G X e).mpr heX
    · rw [hends] at hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ haC)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he')

theorem subdivide_inPi_subVerts_iff_count {m : ℕ} (F : Finset (Fin m)) (T : Finset (Fin (2 * m)))
    (hT : ∀ j, j ∈ T ↔ ∃ e ∈ F, e.val = j.val / 2) : T.card = 2 * F.card := by
  have h2 : (F ×ˢ (Finset.univ : Finset (Fin 2))).card = F.card * 2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have key : (F ×ˢ (Finset.univ : Finset (Fin 2))).card = T.card := by
    apply Finset.card_bij (fun (p : Fin m × Fin 2) _ => (⟨2 * p.1.val + p.2.val, by
      have := p.1.isLt; have := p.2.isLt; omega⟩ : Fin (2 * m)))
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [hT]
      refine ⟨p.1, hp.1, ?_⟩
      show p.1.val = (2 * p.1.val + p.2.val) / 2
      have := p.2.isLt
      omega
    · intro p _ q _ h
      have h' : 2 * p.1.val + p.2.val = 2 * q.1.val + q.2.val := congrArg Fin.val h
      have := p.2.isLt
      have := q.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro j hj
      obtain ⟨e, he, hej⟩ := (hT j).mp hj
      refine ⟨(e, ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩),
        Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
      apply Fin.ext
      show 2 * e.val + j.val % 2 = j.val
      omega
  omega

theorem subdivide_inPi_subVerts_iff_ce_card (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n)
    (hv : v ∈ X) :
    ((subdivide_inPi_subVerts_iff_H G).compEdges (subVerts G X) (Fin.castAdd G.m v)).card =
      2 * (G.toM.compEdges X v).card :=
  subdivide_inPi_subVerts_iff_count (G.toM.compEdges X v) _
    (subdivide_inPi_subVerts_iff_ce_mem G X v hv)

theorem subdivide_inPi_subVerts_iff_at (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n)
    (hv : v ∈ X) :
    ((subdivide_inPi_subVerts_iff_H G).compEdges (subVerts G X) (Fin.castAdd G.m v)).card + 1 ≤
        ((subdivide_inPi_subVerts_iff_H G).compVerts (subVerts G X) (Fin.castAdd G.m v)).card + 0 ↔
      (G.toM.compEdges X v).card + 1 ≤ (G.toM.compVerts X v).card + 0 := by
  rw [subdivide_inPi_subVerts_iff_cv_card G X v hv, subdivide_inPi_subVerts_iff_ce_card G X v hv]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem subdivide_inPi_subVerts_iff_reach (G : Graph) (Y : Finset (Fin (G.n + G.m)))
    (x y : Fin (G.n + G.m))
    (hr : ((subdivide_inPi_subVerts_iff_H G).adjGraph Y).Reachable x y) :
    (subdivide_inPi_subVerts_iff_H G).compVerts Y x = (subdivide_inPi_subVerts_iff_H G).compVerts Y y ∧
    (subdivide_inPi_subVerts_iff_H G).compEdges Y x = (subdivide_inPi_subVerts_iff_H G).compEdges Y y := by
  have hCV : (subdivide_inPi_subVerts_iff_H G).compVerts Y x =
      (subdivide_inPi_subVerts_iff_H G).compVerts Y y := by
    ext z
    rw [MGraph.inPi_zero_mono_mem_compVerts, MGraph.inPi_zero_mono_mem_compVerts]
    exact ⟨fun h => ⟨h.1, hr.symm.trans h.2⟩, fun h => ⟨h.1, hr.trans h.2⟩⟩
  refine ⟨hCV, ?_⟩
  ext f
  rw [MGraph.inPi_zero_mono_mem_compEdges, MGraph.inPi_zero_mono_mem_compEdges, hCV]

theorem subdivide_inPi_subVerts_iff_main (G : Graph) (X : Finset (Fin G.n)) :
    (subdivide_inPi_subVerts_iff_H G).InPi 0 (subVerts G X) ↔ G.toM.InPi 0 X := by
  constructor
  · intro h v hv
    exact (subdivide_inPi_subVerts_iff_at G X v hv).mp
      (h _ ((subdivide_inPi_subVerts_iff_mem_cast G X v).mpr hv))
  · intro h x hx
    have hx' := hx
    unfold subVerts at hx'
    rcases Finset.mem_union.mp hx' with hx1 | hx1
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
      exact (subdivide_inPi_subVerts_iff_at G X u hu).mpr (h u hu)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx1
      have ha : (G.ends e).out.1 ∈ G.ends e := Sym2.out_fst_mem _
      have haX : (G.ends e).out.1 ∈ X := (MGraph.inPi_zero_mono_mem_edgesIn G.toM).mp he _ ha
      have hr := (subdivide_inPi_subVerts_iff_adj G X _ e haX he ha).reachable
      obtain ⟨h1, h2⟩ := subdivide_inPi_subVerts_iff_reach G (subVerts G X) _ _ hr.symm
      rw [h1, h2]
      exact (subdivide_inPi_subVerts_iff_at G X _ haX).mpr (h _ haX)

-- proof of `subdivide_inPi_subVerts_iff` by claude-opus (fallback, compile round 1)
/-- Subdividing preserves being a forest, in both directions: the components
of `H[subVerts G X]` correspond to the components `C` of `G[X]`, the one of
`C` having `|V(C)| + |E(C)|` vertices and `2|E(C)|` edges, so
`2|E(C)| + 1 ≤ |V(C)| + |E(C)| ↔ |E(C)| + 1 ≤ |V(C)|`. (A loop of `G` at `v`
becomes two parallel edges `v – w_e`, a 2-cycle.) -/
theorem subdivide_inPi_subVerts_iff (G : Graph) (X : Finset (Fin G.n)) :
    (subdivide G).toM.InPi 0 (subVerts G X) ↔ G.toM.InPi 0 X := by
  exact subdivide_inPi_subVerts_iff_main G X

theorem subdivide_inPi_add_pendants_transport (G : Graph) {T T' : Finset (Fin (G.n + G.m))}
    (hT : T = T') (h : (subdivide G).toM.InPi 0 T') : (subdivide G).toM.InPi 0 T :=
  Eq.mpr (congrArg (fun S : Finset (Fin (G.n + G.m)) => (subdivide G).toM.InPi 0 S) hT) h

theorem subdivide_inPi_add_pendants_castAdd_ne (G : Graph) (i : Fin G.n) (e : Fin G.m) :
    Fin.castAdd G.m i ≠ Fin.natAdd G.n e := by
  intro h
  have h1 := congrArg Fin.val h
  have hi := i.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

theorem subdivide_inPi_add_pendants_ndiag (G : Graph) (a : Fin G.n) (e : Fin G.m) :
    ¬ (s(Fin.castAdd G.m a, Fin.natAdd G.n e) : Sym2 (Fin (G.n + G.m))).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  exact subdivide_inPi_add_pendants_castAdd_ne G a e

theorem subdivide_inPi_add_pendants_ndiag' (G : Graph) (a : Fin G.n) (e : Fin G.m) :
    ¬ (s(Fin.natAdd G.n e, Fin.castAdd G.m a) : Sym2 (Fin (G.n + G.m))).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  exact fun h => subdivide_inPi_add_pendants_castAdd_ne G a e h.symm

theorem subdivide_inPi_add_pendants_mem_subVerts_natAdd (G : Graph) (X : Finset (Fin G.n))
    (e : Fin G.m) : Fin.natAdd G.n e ∈ subVerts G X ↔ e ∈ G.toM.edgesIn X := by
  unfold subVerts
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, _, ha⟩ | ⟨b, hb, hb'⟩)
    · exact absurd ha (subdivide_inPi_add_pendants_castAdd_ne G a e)
    · rw [← (Fin.natAdd_inj G.n).mp hb']
      exact hb
  · intro h
    exact Or.inr ⟨e, h, rfl⟩

theorem subdivide_inPi_add_pendants_mem_subVerts_castAdd (G : Graph) (X : Finset (Fin G.n))
    (a : Fin G.n) : Fin.castAdd G.m a ∈ subVerts G X ↔ a ∈ X := by
  unfold subVerts
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨b, hb, hba⟩ | ⟨b, _, hba⟩)
    · rw [Fin.castAdd_inj] at hba
      rw [← hba]
      exact hb
    · exact absurd hba.symm (subdivide_inPi_add_pendants_castAdd_ne G a b)
  · intro h
    exact Or.inl ⟨a, h, rfl⟩

theorem subdivide_inPi_add_pendants_castAdd_mem_ins (G : Graph) (X : Finset (Fin G.n))
    (F : Finset (Fin G.m)) (e : Fin G.m) (a : Fin G.n)
    (h : Fin.castAdd G.m a ∈ insert (Fin.natAdd G.n e) (subVerts G X ∪ F.image (Fin.natAdd G.n))) :
    a ∈ X := by
  rcases Finset.mem_insert.mp h with h1 | h1
  · exact absurd h1 (subdivide_inPi_add_pendants_castAdd_ne G a e)
  · rcases Finset.mem_union.mp h1 with h2 | h2
    · exact (subdivide_inPi_add_pendants_mem_subVerts_castAdd G X a).mp h2
    · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
      exact absurd hb.symm (subdivide_inPi_add_pendants_castAdd_ne G a b)

theorem subdivide_inPi_add_pendants_ends_natAdd (G : Graph) (f : Fin (subdivide G).m)
    (e : Fin G.m) (hw : Fin.natAdd G.n e ∈ (subdivide G).ends f) :
    f.val / 2 = e.val ∧
      ((f.val % 2 = 0 ∧ (subdivide G).ends f = s(Fin.castAdd G.m (G.ends e).out.1, Fin.natAdd G.n e)) ∨
       (f.val % 2 = 1 ∧ (subdivide G).ends f = s(Fin.natAdd G.n e, Fin.castAdd G.m (G.ends e).out.2))) := by
  obtain ⟨e', he', hcase⟩ := subdivide_simpleOn_desc G f
  rcases hcase with ⟨hp, hend⟩ | ⟨hp, hend⟩
  · rw [hend] at hw
    rcases Sym2.mem_iff.mp hw with h1 | h1
    · exact absurd h1.symm (subdivide_inPi_add_pendants_castAdd_ne G _ e)
    · have hee := (Fin.natAdd_inj G.n).mp h1
      subst hee
      exact ⟨he'.symm, Or.inl ⟨hp, hend⟩⟩
  · rw [hend] at hw
    rcases Sym2.mem_iff.mp hw with h1 | h1
    · have hee := (Fin.natAdd_inj G.n).mp h1
      subst hee
      exact ⟨he'.symm, Or.inr ⟨hp, hend⟩⟩
    · exact absurd h1.symm (subdivide_inPi_add_pendants_castAdd_ne G _ e)

theorem subdivide_inPi_add_pendants_mem_edgesIn (G : Graph) (X : Finset (Fin G.n))
    (e : Fin G.m) (h1 : (G.ends e).out.1 ∈ X) (h2 : (G.ends e).out.2 ∈ X) :
    e ∈ G.toM.edgesIn X := by
  refine (MGraph.inPi_zero_mono_mem_edgesIn G.toM).mpr ?_
  intro u hu
  have hu' : u ∈ G.ends e := hu
  have hq : G.ends e = s((G.ends e).out.1, (G.ends e).out.2) := (Quot.out_eq (G.ends e)).symm
  rw [hq, Sym2.mem_iff] at hu'
  rcases hu' with rfl | rfl
  · exact h1
  · exact h2

theorem subdivide_inPi_add_pendants_induct (G : Graph) (X : Finset (Fin G.n))
    (h : (subdivide G).toM.InPi 0 (subVerts G X)) (F : Finset (Fin G.m)) :
    (∀ e ∈ F, e ∉ G.toM.edgesIn X) →
      (subdivide G).toM.InPi 0 (subVerts G X ∪ F.image (Fin.natAdd G.n)) := by
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have hE : subVerts G X ∪ (∅ : Finset (Fin G.m)).image (Fin.natAdd G.n) = subVerts G X := by
      rw [Finset.image_empty, Finset.union_empty]
    exact subdivide_inPi_add_pendants_transport G hE h
  | insert e F heF ih =>
    intro hF
    have ih' := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    have hv : Fin.natAdd G.n e ∉ subVerts G X ∪ F.image (Fin.natAdd G.n) := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h1
      · exact hF e (Finset.mem_insert_self e F)
          ((subdivide_inPi_add_pendants_mem_subVerts_natAdd G X e).mp h1)
      · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h1
        have hbe' := (Fin.natAdd_inj G.n).mp hbe
        exact heF (by rw [← hbe']; exact hb)
    have hT : subVerts G X ∪ (insert e F).image (Fin.natAdd G.n) =
        insert (Fin.natAdd G.n e) (subVerts G X ∪ F.image (Fin.natAdd G.n)) := by
      rw [Finset.image_insert, Finset.union_insert]
    refine subdivide_inPi_add_pendants_transport G hT ?_
    refine MGraph.inPi_zero_insert_pendant (subdivide G).toM ih' hv ?_
    intro f hf f' hf' hfw hf'w
    have hfall : ∀ u ∈ (subdivide G).ends f,
        u ∈ insert (Fin.natAdd G.n e) (subVerts G X ∪ F.image (Fin.natAdd G.n)) :=
      (MGraph.inPi_zero_mono_mem_edgesIn (subdivide G).toM).mp hf
    have hf'all : ∀ u ∈ (subdivide G).ends f',
        u ∈ insert (Fin.natAdd G.n e) (subVerts G X ∪ F.image (Fin.natAdd G.n)) :=
      (MGraph.inPi_zero_mono_mem_edgesIn (subdivide G).toM).mp hf'
    obtain ⟨hdf, hcf⟩ := subdivide_inPi_add_pendants_ends_natAdd G f e hfw
    obtain ⟨hdf', hcf'⟩ := subdivide_inPi_add_pendants_ends_natAdd G f' e hf'w
    have hnot : e ∉ G.toM.edgesIn X := hF e (Finset.mem_insert_self e F)
    have hff : f = f' := by
      rcases hcf with ⟨hp, hend⟩ | ⟨hp, hend⟩ <;>
        rcases hcf' with ⟨hp', hend'⟩ | ⟨hp', hend'⟩
      · exact Fin.ext (by omega)
      · have h1 := hfall (Fin.castAdd G.m (G.ends e).out.1)
          (by rw [hend]; exact Sym2.mem_mk_left _ _)
        have h2 := hf'all (Fin.castAdd G.m (G.ends e).out.2)
          (by rw [hend']; exact Sym2.mem_mk_right _ _)
        exact absurd (subdivide_inPi_add_pendants_mem_edgesIn G X e
          (subdivide_inPi_add_pendants_castAdd_mem_ins G X F e _ h1)
          (subdivide_inPi_add_pendants_castAdd_mem_ins G X F e _ h2)) hnot
      · have h1 := hfall (Fin.castAdd G.m (G.ends e).out.2)
          (by rw [hend]; exact Sym2.mem_mk_right _ _)
        have h2 := hf'all (Fin.castAdd G.m (G.ends e).out.1)
          (by rw [hend']; exact Sym2.mem_mk_left _ _)
        exact absurd (subdivide_inPi_add_pendants_mem_edgesIn G X e
          (subdivide_inPi_add_pendants_castAdd_mem_ins G X F e _ h2)
          (subdivide_inPi_add_pendants_castAdd_mem_ins G X F e _ h1)) hnot
      · exact Fin.ext (by omega)
    refine ⟨hff, ?_⟩
    show ¬ ((subdivide G).ends f).IsDiag
    rcases hcf with ⟨_, hend⟩ | ⟨_, hend⟩
    · exact hend ▸ subdivide_inPi_add_pendants_ndiag G (G.ends e).out.1 e
    · exact hend ▸ subdivide_inPi_add_pendants_ndiag' G (G.ends e).out.2 e

theorem subdivide_inPi_add_pendants_set_eq (G : Graph) (X : Finset (Fin G.n)) :
    univ \ (univ \ X).image (Fin.castAdd G.m) =
      subVerts G X ∪ (univ \ G.toM.edgesIn X).image (Fin.natAdd G.n) := by
  ext v
  induction v using Fin.addCases with
  | left i =>
    have hL : Fin.castAdd G.m i ∈ univ \ (univ \ X).image (Fin.castAdd G.m) ↔ i ∈ X := by
      rw [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨_, hn⟩
        by_contra hi
        exact hn ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · intro hi
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨a, ha, hai⟩
        rw [Fin.castAdd_inj] at hai
        subst hai
        exact (Finset.mem_sdiff.mp ha).2 hi
    rw [hL, Finset.mem_union, subdivide_inPi_add_pendants_mem_subVerts_castAdd, Finset.mem_image]
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨a, _, ha⟩)
      · exact h
      · exact absurd ha.symm (subdivide_inPi_add_pendants_castAdd_ne G i a)
  | right e =>
    have hL : Fin.natAdd G.n e ∈ univ \ (univ \ X).image (Fin.castAdd G.m) := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      exact subdivide_inPi_add_pendants_castAdd_ne G a e ha
    constructor
    · intro _
      by_cases he : e ∈ G.toM.edgesIn X
      · exact Finset.mem_union.mpr
          (Or.inl ((subdivide_inPi_add_pendants_mem_subVerts_natAdd G X e).mpr he))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩))
    · intro _
      exact hL

-- proof of `subdivide_inPi_add_pendants` by claude-haiku (fallback, compile round 5)
/-- Adding the remaining subdivision vertices keeps a forest: the vertices of
`subdivide G` outside the copy of `univ \ X` are `subVerts G X` plus the
vertices `w_e` with `e ∉ edgesIn X`; each such `w_e` has at most one
(non-loop) edge into that set, since some end of `e` is outside `X`, and the
`w_e` are pairwise non-adjacent. Add them one at a time with
`MGraph.inPi_zero_insert_pendant`. -/
theorem subdivide_inPi_add_pendants (G : Graph) (X : Finset (Fin G.n))
    (h : (subdivide G).toM.InPi 0 (subVerts G X)) :
    (subdivide G).toM.InPi 0 (univ \ (univ \ X).image (Fin.castAdd G.m)) := by
  exact subdivide_inPi_add_pendants_transport G (subdivide_inPi_add_pendants_set_eq G X)
    (subdivide_inPi_add_pendants_induct G X h (univ \ G.toM.edgesIn X)
      (fun e he => (Finset.mem_sdiff.mp he).2))

-- proof of `loopVerts_subset_of_isFVS` by claude-haiku (fallback, compile round 1)
/-- Every FVS of `G` contains all loop vertices (`MGraph.not_mem_of_loop`), so
`loopVerts G` lies in its copy in `subdivide G`. -/
theorem loopVerts_subset_of_isFVS (G : Graph) {S : Finset (Fin G.n)} (hS : G.IsFVS S) :
    loopVerts G ⊆ S.image (Fin.castAdd G.m) := by
  classical
  intro x hx
  unfold loopVerts at hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨-, e, he⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
  by_contra hvS
  unfold Graph.IsFVS Graph.IsFVSOn at hS
  obtain ⟨-, hF⟩ := hS
  exact MGraph.not_mem_of_loop G.toM hF he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩)

-- proof of `card_loopVerts_le_of_isFVS` by claude-haiku (fallback, compile round 2)
/-- An FVS of `G` has at least `|loopVerts G|` vertices
(from `loopVerts_subset_of_isFVS`, `Fin.castAdd` being injective). -/
theorem card_loopVerts_le_of_isFVS (G : Graph) {S : Finset (Fin G.n)} (hS : G.IsFVS S) :
    (loopVerts G).card ≤ S.card := by
  exact (Finset.card_le_card (loopVerts_subset_of_isFVS G hS)).trans Finset.card_image_le

-- proof of `subdivide_isFVS_of_isFVS` by claude-haiku (fallback, compile round 2)
/-- The copy of an FVS of `G` is an FVS of `subdivide G`: with `X = univ \ S`,
`H - S = H[univ \ (univ \ X)]`, a forest by `subdivide_inPi_subVerts_iff` and
`subdivide_inPi_add_pendants`. -/
theorem subdivide_isFVS_of_isFVS (G : Graph) {S : Finset (Fin G.n)} (hS : G.IsFVS S) :
    (subdivide G).IsFVS (S.image (Fin.castAdd G.m)) := by
  unfold Graph.IsFVS Graph.IsFVSOn at hS ⊢
  obtain ⟨-, hF⟩ := hS
  refine ⟨Finset.subset_univ _, ?_⟩
  have h1 : (subdivide G).toM.InPi 0 (subVerts G (univ \ S)) :=
    (subdivide_inPi_subVerts_iff G (univ \ S)).mpr hF
  have h2 := subdivide_inPi_add_pendants G (univ \ S) h1
  have hset : (univ \ ((univ \ (univ \ S)).image (Fin.castAdd G.m)) : Finset (Fin (G.n + G.m)))
      = univ \ S.image (Fin.castAdd G.m) := by
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
  exact (congrArg (fun T : Finset (Fin (G.n + G.m)) => (subdivide G).toM.InPi 0 T) hset).mp h2

-- proof of `exists_subdivide_fvs` by claude-haiku (fallback, compile round 2)
/-- An FVS of `G` of size `≤ k` gives an FVS of `(subdivide G)[univ \ D₀]`
of size `≤ k - |D₀|`, `D₀ = loopVerts G`: take `T = S.image castAdd \ D₀`
(`subdivide_isFVS_of_isFVS`, `loopVerts_subset_of_isFVS`,
`Graph.isFVSOn_univ_sdiff`). -/
theorem exists_subdivide_fvs (G : Graph) {S : Finset (Fin G.n)} {k : ℕ} (hS : G.IsFVS S)
    (hk : S.card ≤ k) :
    ∃ T : Finset (Fin (G.n + G.m)), T.card ≤ k - (loopVerts G).card ∧
      (subdivide G).IsFVSOn (univ \ loopVerts G) T := by
  have hT0 := subdivide_isFVS_of_isFVS G hS
  have hD := loopVerts_subset_of_isFVS G hS
  refine ⟨(S.image (Fin.castAdd G.m)) \ loopVerts G, ?_, Graph.isFVSOn_univ_sdiff hT0 hD⟩
  have h1 := card_loopVerts_le_of_isFVS G hS
  have h2 : (S.image (Fin.castAdd G.m)).card ≤ S.card := Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hD]
  omega

theorem subVerts_project_subset_natAdd (G : Graph) (T : Finset (Fin (G.n + G.m)))
    (e : Fin G.m) (he : ∀ v ∈ G.ends e, v ∈ univ \ project G T)
    (hT : Fin.natAdd G.n e ∈ T) : False := by
  have hmem : (G.ends e).out.1 ∈ G.ends e := Sym2.out_fst_mem _
  have hin : (G.ends e).out.1 ∈ univ \ project G T := he _ hmem
  have hp : (G.ends e).out.1 ∈ project G T := by
    unfold project
    refine Finset.mem_image.mpr ⟨Fin.natAdd G.n e, hT, ?_⟩
    have hnot : ¬ ((Fin.natAdd G.n e).val < G.n) := by
      rw [Fin.val_natAdd]; omega
    simp only [dif_neg hnot]
    have hE : (⟨(Fin.natAdd G.n e).val - G.n, by have := e.isLt; rw [Fin.val_natAdd]; omega⟩ : Fin G.m) = e :=
      Fin.ext (by show (Fin.natAdd G.n e).val - G.n = e.val; rw [Fin.val_natAdd]; omega)
    exact congrArg (fun f => (G.ends f).out.1) hE
  exact (Finset.mem_sdiff.mp hin).2 hp

-- proof of `subVerts_project_subset` by claude-haiku (fallback, compile round 4)
/-- The subdivision of `G[univ \ project G T]` avoids `T`: a copied vertex
`castAdd x ∈ T` would put `x` into `project G T`, and a subdivision vertex
`w_e ∈ T` would put the end `(G.ends e).out.1` of `e` into `project G T`. -/
theorem subVerts_project_subset (G : Graph) (T : Finset (Fin (G.n + G.m))) :
    subVerts G (univ \ project G T) ⊆ univ \ T := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxT => ?_⟩
  unfold subVerts at hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    refine (Finset.mem_sdiff.mp ha).2 ?_
    unfold project
    refine Finset.mem_image.mpr ⟨Fin.castAdd G.m a, hxT, ?_⟩
    have hlt : (Fin.castAdd G.m a).val < G.n := a.isLt
    simp only [dif_pos hlt]
    exact Fin.ext rfl
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    have he' : ∀ v ∈ G.ends e, v ∈ univ \ project G T := by
      have h2 := he
      simp only [MGraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2
    exact subVerts_project_subset_natAdd G T e he' hxT

-- proof of `project_isFVS` by claude-haiku (fallback, compile round 3)
/-- Projecting an FVS back: if `T` is an FVS of `(subdivide G)[univ \ D₀]`
then `project G (T ∪ D₀)` is an FVS of `G` (`T ∪ D₀` is an FVS of
`subdivide G`; use `subVerts_project_subset`, heredity and
`subdivide_inPi_subVerts_iff`). -/
theorem project_isFVS (G : Graph) {T : Finset (Fin (G.n + G.m))}
    (hT : (subdivide G).IsFVSOn (univ \ loopVerts G) T) :
    G.IsFVS (project G (T ∪ loopVerts G)) := by
  unfold Graph.IsFVSOn at hT
  obtain ⟨-, hF⟩ := hT
  have hsub : subVerts G (univ \ project G (T ∪ loopVerts G)) ⊆ (univ \ loopVerts G) \ T := by
    intro x hx
    have h1 := subVerts_project_subset G (T ∪ loopVerts G) hx
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or] at h1 ⊢
    tauto
  unfold Graph.IsFVS Graph.IsFVSOn
  refine ⟨Finset.subset_univ _, ?_⟩
  exact (subdivide_inPi_subVerts_iff G _).mp (MGraph.inPi_zero_mono _ hF hsub)

-- proof of `card_project_le` by claude-haiku (fallback, compile round 1)
/-- `project` is an image, so it does not increase the size. -/
theorem card_project_le (G : Graph) (S : Finset (Fin (G.n + G.m))) :
    (project G S).card ≤ S.card := by
  unfold project
  exact Finset.card_image_le

end SubexpDeletion
