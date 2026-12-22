module

public import SubexpDeletion.PD
public import SubexpDeletion.Proofs.PdTrialMain
public import SubexpDeletion.Proofs.RandomizedMain
public import SubexpDeletion.Proofs.PdCnfMain
public import SubexpDeletion.Proofs.CountReduce
public import SubexpDeletion.Proofs.ShorteningMain
public import SubexpDeletion.Proofs.FamilyMain
public import SubexpDeletion.Proofs.Amplification

@[expose] public section

/-!
# `thm:pd` (compression step and main theorem): general facts

General facts used by `SubexpDeletion/Proofs/PdAlgMain.lean` (prefix `pda`):

* `firstSome`: evaluation, cost and tape-independence;
* the form `Σ_v d_v` and the literals recovered by `countReduce`;
* renumbering a vertex set (`MGraph.toGraph`, `toLocal`, `fromLocal`): an
  injective vertex map with a matching edge map preserves `Π_r`;
* counting: the size of `F(G, B)`, families hit by a small set, the vertices
  and edges of `G'`;
* tape probabilities: independence of disjoint address sets;
* real arithmetic: `s(x)`, and the bound shape `2^{a x} P^b`.

Reused from the imports (do not restate):
* `MGraph.famInPi_mono` (`Π_r` is hereditary), `MGraph.famCompEdges_eq`
  (`compEdges X v = edgesIn (compVerts X v)`), `MGraph.famInPi_comp_bound`;
* `sat_append`, `sat_congr`, `width3_append`, `varsLt_append`, `varsLt_mono`,
  `lit_eval_neg` (`SubexpDeletion.CnfBasic`); `numV_split1`, `numV_pad`,
  `cr_spec`, `cr_time`, `cr_tape` (`Proofs/CountReduce.lean`);
* `rtr_card_indep`, `rtr_addr_injective`, `rtr_loop_local`,
  `rtr_markOf_valid`, `rtr_markValid_m_le` (`Proofs/RandomizedTrial.lean`);
* `rnd_tapeProb_*`, `rnd_uniform_T0`, `rnd_ne_none_ge`
  (`Proofs/RandomizedHelpers.lean`);
* `amplification`, `pdt_pdQ_ge`.
-/

open Finset Algolean.Algorithms Cslib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SubexpDeletion

/-! ## `firstSome` -/

section FirstSome

universe v

variable {Q : Type → Type v} {α β : Type}

-- proof of `pda_firstSome_eval_none_iff` by claude-haiku (fallback, compile round 1)
/-- `firstSome` returns `none` iff every call returns `none`.
Proof: induction on `l`; `simp [firstSome]`, then split on `(f b).eval M`
(`cases h : (f b).eval M`), using the induction hypothesis. -/
theorem pda_firstSome_eval_none_iff (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α)) :
    (firstSome l f).eval M = none ↔ ∀ b ∈ l, (f b).eval M = none := by
  induction l with
  | nil => simp [firstSome]
  | cons b bs ih =>
    simp only [firstSome, Prog.eval_bind]
    cases h : (f b).eval M with
    | none => simp [h, ih]
    | some a => simp [h]

-- proof of `pda_firstSome_eval_some` by claude-haiku (fallback, compile round 1)
/-- A `some` answer of `firstSome` is the answer of one of the calls.
Proof: induction on `l`; `simp [firstSome]`; split on `(f b).eval M`. -/
theorem pda_firstSome_eval_some (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α))
    (a : α) (h : (firstSome l f).eval M = some a) : ∃ b ∈ l, (f b).eval M = some a := by
  induction l with
  | nil => simp [firstSome] at h
  | cons b bs ih =>
    simp only [firstSome, Prog.eval_bind] at h
    cases h1 : (f b).eval M with
    | none =>
      rw [h1] at h
      obtain ⟨c, hc, hc'⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem b hc, hc'⟩
    | some x =>
      rw [h1] at h
      exact ⟨b, List.mem_cons_self, by rw [h1]; simp_all⟩

-- proof of `pda_firstSome_eval_congr` by claude-haiku (fallback, compile round 1)
/-- `firstSome` gives the same answer under two models if every call does.
Proof: induction on `l`; `simp [firstSome]`; rewrite with the hypothesis for
the head and split on its value. -/
theorem pda_firstSome_eval_congr (M M' : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α))
    (h : ∀ b ∈ l, (f b).eval M = (f b).eval M') :
    (firstSome l f).eval M = (firstSome l f).eval M' := by
  induction l with
  | nil => simp [firstSome]
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    simp only [firstSome, Prog.eval_bind]
    rw [hb]
    cases (f b).eval M' with
    | none => exact ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    | some a => rfl

-- proof of `pda_firstSome_time_le` by claude-haiku (fallback, compile round 1)
/-- The cost of `firstSome` is at most `|l|` times a bound on each call.
Proof: induction on `l`; `simp [firstSome, Prog.time_bind]`; the head costs
at most `B`, and the continuation costs `0` (`some`) or the tail
(`none`, induction hypothesis); `push_cast` and `nlinarith`/`linarith` with
`0 ≤ B`. -/
theorem pda_firstSome_time_le (M : Model Q ℕ) (l : List β) (f : β → Prog Q (Option α))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ b ∈ l, (((f b).time M : ℕ) : ℝ) ≤ B) :
    (((firstSome l f).time M : ℕ) : ℝ) ≤ l.length * B := by
  induction l with
  | nil => simp [firstSome]
  | cons b bs ih =>
    have hb := hB b List.mem_cons_self
    have ih' := ih (fun c hc => hB c (List.mem_cons_of_mem b hc))
    have hsucc : ((bs.length + 1 : ℕ) : ℝ) * B = (bs.length : ℝ) * B + B := by push_cast; ring
    simp only [firstSome, Prog.time_bind, List.length_cons]
    cases h1 : (f b).eval M with
    | none => simp only [h1]; push_cast; linarith
    | some a => simp only [h1, Prog.time_pure, add_zero]; push_cast; nlinarith

end FirstSome

/-! ## The form `Σ_v d_v` -/

/-- `Σ_{v < n} x_v` is the number of true variables among the first `n`. -/
theorem pda_linVal_dForm {N n : ℕ} (hn : n ≤ N) (α : Fin N → Bool) :
    linVal N (List.replicate n 1) α =
      ((univ : Finset (Fin n)).filter (fun v => CNF.extend α v.val = true)).card := by
  unfold linVal
  have h1 : ∀ i : Fin N, (List.replicate n 1).getD i.val 0 * (α i).toNat =
      if i.val < n ∧ α i = true then 1 else 0 := by
    intro i
    by_cases hi : i.val < n
    · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      cases α i <;> simp [hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi)]
      simp [hi]
  simp_rw [h1]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Finset.card_bij' (fun i hi => (⟨i.val, (Finset.mem_filter.1 hi).2.1⟩ : Fin n))
    (fun v _ => (⟨v.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [CNF.extend, i.isLt, hi'.2]
  · intro v hv
    have hv' := (Finset.mem_filter.1 hv).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨v.isLt, ?_⟩
    simpa [CNF.extend, show v.val < N by omega] using hv'
  · intro i hi; rfl
  · intro v hv; rfl

-- proof of `pda_dLit_filter` by claude-haiku (fallback, compile round 2)
/-- The `d_v` literals recovered by self-reduction: if every returned literal
is true under `β` and each `d_v` or `¬d_v` is returned, then
`{v : d_v returned} = {v : β v = true}`.
Proof: `ext v`; `simp`; `Graph.dLit` is `⟨v, true⟩`, so `(J.dLit v).eval β = β v`
and `(J.dLit v).neg.eval β = !β v` (`lit_eval_neg`). If `d_v` is returned,
`β v = true`; otherwise `¬d_v` is returned, so `β v = false`. -/
theorem pda_dLit_filter (J : Graph) (us : List Lit) (β : ℕ → Bool)
    (htrue : ∀ u ∈ us, u.eval β = true)
    (hall : ∀ v : Fin J.n, J.dLit v ∈ us ∨ (J.dLit v).neg ∈ us) :
    (univ : Finset (Fin J.n)).filter (fun v => J.dLit v ∈ us) =
      (univ : Finset (Fin J.n)).filter (fun v => β v.val = true) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hmem
    have h := htrue _ hmem
    simpa [Lit.eval, Graph.dLit] using h
  · intro hβ
    by_contra hnot
    rcases hall v with h | h
    · exact hnot h
    · have h' := htrue _ h
      simp [Lit.eval, Lit.neg, Graph.dLit, hβ] at h'

/-! ## Renumbering preserves `Π_r` -/

section Transfer

variable {V₁ V₂ E₁ E₂ : Type*} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq E₁] [DecidableEq E₂]

-- proof of `pda_tr_adj` by claude-haiku (fallback, compile round 2)
/-- Adjacency in `G₂[f(X)]` between images is adjacency in `G₁[X]`, when `f`
is injective, `φ` maps edges to edges with the mapped ends, and every edge of
`G₂` with both ends in `f(X)` comes from `G₁`.
Proof: unfold `MGraph.adjGraph`. (→) the edge `e₂` with ends `s(f u, f v)`
has both ends in `f(X)`, so `e₂ = φ e₁` (`hsurj`); `Sym2.map f (ends e₁) =
s(f u, f v)` and `Sym2.map` is injective for injective `f`
(`Sym2.map.injective`), so `ends e₁ = s(u, v)`; `u ∈ X`, `v ∈ X` from
`Finset.mem_image` and `hf`. (←) `ends (φ e₁) = Sym2.map f s(u, v) = s(f u, f v)`
(`Sym2.map_pair_eq`), `f u ≠ f v` by `hf`. -/
theorem pda_tr_adj (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (u v : V₁) :
    (G₂.adjGraph (X.image f)).Adj (f u) (f v) ↔ (G₁.adjGraph X).Adj u v := by
  simp only [MGraph.adjGraph, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, hau⟩, ⟨b, hb, hbv⟩, hne, e₂, he₂⟩
    have hua : a = u := hf hau
    have hvb : b = v := hf hbv
    subst hua
    subst hvb
    have hwin : ∀ w ∈ G₂.ends e₂, w ∈ X.image f := by
      intro w hw
      rw [he₂, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_image_of_mem f ha
      · exact Finset.mem_image_of_mem f hb
    obtain ⟨e₁, he₁⟩ := hsurj e₂ hwin
    have h1 := hends e₁
    rw [he₁, he₂] at h1
    have hm : Sym2.map f (G₁.ends e₁) = Sym2.map f s(a, b) := by
      rw [Sym2.map_mk, ← h1]
    have hse : G₁.ends e₁ = s(a, b) := Sym2.map.injective hf hm
    exact ⟨ha, hb, fun h => hne (congrArg f h), e₁, hse⟩
  · rintro ⟨ha, hb, hne, e, he⟩
    refine ⟨⟨u, ha, rfl⟩, ⟨v, hb, rfl⟩, fun h => hne (hf h), φ e, ?_⟩
    rw [hends e, he, Sym2.map_mk]

-- proof of `pda_tr_reach` by claude-haiku (fallback, compile round 1)
/-- Reachability in `G₂[f(X)]` between images is reachability in `G₁[X]`.
Proof: (←) `f` is a graph homomorphism `G₁.adjGraph X →g G₂.adjGraph (f X)`
by `pda_tr_adj`, so `SimpleGraph.Reachable.map`. (→) `g = Function.invFun f`
is a homomorphism back: an edge `a ~ b` of `G₂.adjGraph (f X)` has `a, b ∈ f(X)`
(`MGraph.adjGraph`), so `a = f a'`, `b = f b'`, `pda_tr_adj` gives `a' ~ b'`,
and `g (f a') = a'` (`Function.leftInverse_invFun hf`); map the walk and
rewrite `g (f u) = u`, `g (f v) = v`. -/
theorem pda_tr_reach (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (u v : V₁) :
    (G₂.adjGraph (X.image f)).Reachable (f u) (f v) ↔ (G₁.adjGraph X).Reachable u v := by
  constructor
  · intro h
    haveI : Nonempty V₁ := ⟨u⟩
    let g : (G₂.adjGraph (X.image f)) →g (G₁.adjGraph X) :=
      { toFun := Function.invFun f
        map_rel' := by
          intro a b hab
          have hab' := hab
          simp only [MGraph.adjGraph, Finset.mem_image] at hab'
          obtain ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, _, _⟩ := hab'
          have e1 : Function.invFun f (f a') = a' := Function.leftInverse_invFun hf a'
          have e2 : Function.invFun f (f b') = b' := Function.leftInverse_invFun hf b'
          rw [e1, e2]
          exact (pda_tr_adj G₁ G₂ f φ hf hends X hsurj a' b').mp hab }
    have h2 := SimpleGraph.Reachable.map g h
    have e1 : g (f u) = u := Function.leftInverse_invFun hf u
    have e2 : g (f v) = v := Function.leftInverse_invFun hf v
    rw [e1, e2] at h2
    exact h2
  · intro h
    exact SimpleGraph.Reachable.map
      ({ toFun := f, map_rel' := fun {a b} hab => (pda_tr_adj G₁ G₂ f φ hf hends X hsurj a b).mpr hab } :
        (G₁.adjGraph X) →g (G₂.adjGraph (X.image f))) h

-- proof of `pda_tr_compVerts` by claude-haiku (fallback, compile round 1)
/-- Components correspond: `compVerts` of `f v` in `G₂[f(X)]` is the image of
`compVerts` of `v` in `G₁[X]`.
Proof: `ext w`; unfold `MGraph.compVerts`; `simp [Finset.mem_image]`; a
`w ∈ f(X)` is `f w'` with `w' ∈ X`; `pda_tr_reach`. -/
theorem pda_tr_compVerts (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (v : V₁) :
    G₂.compVerts (X.image f) (f v) = (G₁.compVerts X v).image f := by
  ext w
  simp only [MGraph.compVerts, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hr⟩
    exact ⟨a, ⟨ha, (pda_tr_reach G₁ G₂ f φ hf hends X hsurj v a).mp hr⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hr⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (pda_tr_reach G₁ G₂ f φ hf hends X hsurj v a).mpr hr⟩

-- proof of `pda_tr_edgesIn` by claude-haiku (fallback, compile round 1)
/-- Induced edges correspond: for `Y ⊆ X`, `E(G₂[f(Y)]) = φ(E(G₁[Y]))`.
Proof: `ext e₂`; unfold `MGraph.edgesIn`. (→) both ends in `f(Y) ⊆ f(X)`, so
`e₂ = φ e₁` (`hsurj`), and the ends of `e₁` are in `Y` (`hends`,
`Sym2.mem_map`, `hf`). (←) `hends`, `Sym2.mem_map`. -/
theorem pda_tr_edgesIn (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (Y : Finset V₁) (hYX : Y ⊆ X) :
    G₂.edgesIn (Y.image f) = (G₁.edgesIn Y).image φ := by
  ext e₂
  rw [Finset.mem_image]
  simp only [MGraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hall
    have hwin : ∀ v ∈ G₂.ends e₂, v ∈ X.image f := fun v hv => Finset.image_subset_image hYX (hall v hv)
    obtain ⟨e₁, he₁⟩ := hsurj e₂ hwin
    refine ⟨e₁, ?_, he₁⟩
    intro w hw
    have hfw : f w ∈ G₂.ends e₂ := by
      rw [← he₁, hends e₁]
      exact Sym2.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨y, hy, hyf⟩ := Finset.mem_image.mp (hall (f w) hfw)
    rw [← hf hyf]
    exact hy
  · rintro ⟨e₁, hY, rfl⟩
    intro v hv
    rw [hends e₁] at hv
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_image_of_mem f (hY w hw)

theorem pda_inPi_transfer_compEdges (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂)
    (φ : E₁ → E₂)
    (hf : Function.Injective f) (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (v : V₁) :
    G₂.compEdges (X.image f) (f v) = (G₁.compEdges X v).image φ := by
  simp only [MGraph.compEdges]
  rw [pda_tr_edgesIn G₁ G₂ f φ hf hends X hsurj X (subset_refl X),
    pda_tr_compVerts G₁ G₂ f φ hf hends X hsurj v]
  ext e₂
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hQ⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    intro w hw
    have hfw : f w ∈ G₂.ends (φ a) := by
      rw [hends a]
      exact Sym2.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨c, hc, hcf⟩ := hQ (f w) hfw
    rw [← hf hcf]
    exact hc
  · rintro ⟨a, ⟨ha, hP⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    intro w hw
    rw [hends a] at hw
    obtain ⟨c, hc, rfl⟩ := Sym2.mem_map.mp hw
    exact ⟨c, hP c hc, rfl⟩

-- proof of `pda_inPi_transfer` by claude-haiku (fallback, compile round 1)
/-- An injective vertex map with a matching injective edge map that hits every
edge inside `f(X)` preserves `Π_r`: `G₁[X] ∈ Π_r ↔ G₂[f(X)] ∈ Π_r`.
Proof: unfold `MGraph.InPi`; a vertex of `f(X)` is `f v`, `v ∈ X`.
Rewrite `compEdges` as `edgesIn (compVerts)` (`MGraph.famCompEdges_eq`), then
`pda_tr_compVerts`, `pda_tr_edgesIn` (`compVerts X v ⊆ X`,
`MGraph.famCompVerts_sub` or by `Finset.filter_subset`), and
`Finset.card_image_of_injective` for `f` and `φ`. -/
theorem pda_inPi_transfer (G₁ : MGraph V₁ E₁) (G₂ : MGraph V₂ E₂) (f : V₁ → V₂) (φ : E₁ → E₂)
    (hf : Function.Injective f) (hφ : Function.Injective φ)
    (hends : ∀ e, G₂.ends (φ e) = (G₁.ends e).map f)
    (X : Finset V₁) (hsurj : ∀ e₂, (∀ v ∈ G₂.ends e₂, v ∈ X.image f) → ∃ e₁, φ e₁ = e₂)
    (r : ℕ) :
    G₁.InPi r X ↔ G₂.InPi r (X.image f) := by
  unfold MGraph.InPi
  constructor
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have h1 := h v hv
    rw [pda_inPi_transfer_compEdges G₁ G₂ f φ hf hends X hsurj v,
      pda_tr_compVerts G₁ G₂ f φ hf hends X hsurj v,
      Finset.card_image_of_injective _ hφ, Finset.card_image_of_injective _ hf]
    exact h1
  · intro h v hv
    have h1 := h (f v) (Finset.mem_image_of_mem f hv)
    rw [pda_inPi_transfer_compEdges G₁ G₂ f φ hf hends X hsurj v,
      pda_tr_compVerts G₁ G₂ f φ hf hends X hsurj v,
      Finset.card_image_of_injective _ hφ, Finset.card_image_of_injective _ hf] at h1
    exact h1

end Transfer

/-! ## `toGraph`, `toLocal`, `fromLocal` -/

section Renumber

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The vertex of `V` named `i` in the renumbering of `X`. -/
noncomputable def pdaFL (X : Finset V) (i : Fin X.card) : V := (X.equivFin.symm i).1

/-- The edge of `G` named `i` in the renumbering of `E(G[X])`. -/
noncomputable def pdaEL (H : MGraph V E) (X : Finset V) (i : Fin (H.edgesIn X).card) : E :=
  ((H.edgesIn X).equivFin.symm i).1

/-- `pdaFL X` is injective.
Proof: `Subtype.val_injective.comp X.equivFin.symm.injective`. -/
theorem pda_FL_injective (X : Finset V) : Function.Injective (pdaFL X) := by
  exact Subtype.val_injective.comp X.equivFin.symm.injective

/-- `pdaEL H X` is injective.
Proof: `Subtype.val_injective.comp (H.edgesIn X).equivFin.symm.injective`. -/
theorem pda_EL_injective (H : MGraph V E) (X : Finset V) : Function.Injective (pdaEL H X) := by
  exact Subtype.val_injective.comp (H.edgesIn X).equivFin.symm.injective

-- proof of `pda_FL_image_univ` by claude-haiku (fallback, compile round 1)
/-- The renumbered vertices are exactly `X`: `pdaFL X` maps `univ` onto `X`.
Proof: `ext v`; (→) `(X.equivFin.symm i).2`; (←) take `i = X.equivFin ⟨v, hv⟩`,
`Equiv.symm_apply_apply`. -/
theorem pda_FL_image_univ (X : Finset V) : (univ : Finset (Fin X.card)).image (pdaFL X) = X := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (X.equivFin.symm i).2
  · intro hv
    refine ⟨X.equivFin ⟨v, hv⟩, ?_⟩
    unfold pdaFL
    simp

/-- The ends of `pdaEL H X i` are the ends of the renumbered edge `i`, mapped back.
Proof: `unfold MGraph.toGraph Graph.toM pdaFL pdaEL`; `simp only`; with
`p = Quot.out (H.ends e)`, `Sym2.map g s(a, b) = s(g a, g b)`
(`Sym2.map_pair_eq`), `X.equivFin.symm (X.equivFin ⟨p.1, _⟩) = ⟨p.1, _⟩`
(`Equiv.symm_apply_apply`), and `s(p.1, p.2) = H.ends e` (`Quot.out_eq`;
`Sym2.mk` of `Quot.out`). -/
theorem pda_toGraph_ends (H : MGraph V E) (X : Finset V) (i : Fin (H.toGraph X).m) :
    H.ends (pdaEL H X i) = ((H.toGraph X).toM.ends i).map (pdaFL X) := by
  unfold MGraph.toGraph Graph.toM pdaFL pdaEL
  simp only [Sym2.map_mk, Equiv.symm_apply_apply]
  exact (Quot.out_eq _).symm

-- proof of `pda_toGraph_surj` by claude-haiku (fallback, compile round 1)
/-- Every edge of `H` with both ends in `X` is renumbered.
Proof: such an `e` is in `H.edgesIn X` (`MGraph.edgesIn`, `pda_FL_image_univ`);
take `i = (H.edgesIn X).equivFin ⟨e, he⟩`; `Equiv.symm_apply_apply`. -/
theorem pda_toGraph_surj (H : MGraph V E) (X : Finset V) (e : E)
    (he : ∀ v ∈ H.ends e, v ∈ (univ : Finset (Fin X.card)).image (pdaFL X)) :
    ∃ i : Fin (H.toGraph X).m, pdaEL H X i = e := by
  have hmem : e ∈ H.edgesIn X := by
    simp only [MGraph.edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    have h1 := he v hv
    rw [pda_FL_image_univ] at h1
    exact h1
  refine ⟨(H.edgesIn X).equivFin ⟨e, hmem⟩, ?_⟩
  unfold pdaEL
  simp

-- proof of `pda_FL_image_sdiff` by claude-haiku (fallback, compile round 2)
/-- The complement of a local set maps to `X` minus its global image.
Proof: `ext v`; `simp [pdaFL, fromLocal, Finset.mem_image]`; injectivity of
`X.equivFin.symm` and `Subtype.val`, and `pda_FL_image_univ`. -/
theorem pda_FL_image_sdiff (X : Finset V) (S : Finset (Fin X.card)) :
    (univ \ S).image (pdaFL X) = X \ fromLocal X S := by
  ext v
  unfold fromLocal
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(X.equivFin.symm i).2, ?_⟩
    rintro ⟨j, hj, hjeq⟩
    have hji : j = i := X.equivFin.symm.injective (Subtype.ext hjeq)
    exact hi (hji ▸ hj)
  · rintro ⟨hvX, hnot⟩
    refine ⟨X.equivFin ⟨v, hvX⟩, ?_, ?_⟩
    · intro hS
      exact hnot ⟨X.equivFin ⟨v, hvX⟩, hS, congrArg Subtype.val (X.equivFin.symm_apply_apply ⟨v, hvX⟩)⟩
    · exact congrArg Subtype.val (X.equivFin.symm_apply_apply ⟨v, hvX⟩)

/-- `Π_r` is preserved by renumbering: `G[X]` renumbered minus `S` is in `Π_r`
iff `H[X \ fromLocal X S]` is.
Proof: `pda_inPi_transfer` with `G₁ = (H.toGraph X).toM`, `G₂ = H`,
`f = pdaFL X`, `φ = pdaEL H X`, `X = univ \ S` (`pda_FL_injective`,
`pda_EL_injective`, `pda_toGraph_ends`, and `pda_toGraph_surj` since
`(univ \ S).image f ⊆ univ.image f`); rewrite with `pda_FL_image_sdiff`. -/
theorem pda_toGraph_inPi (H : MGraph V E) (X : Finset V) (S : Finset (Fin X.card)) (r : ℕ) :
    (H.toGraph X).toM.InPi r (univ \ S) ↔ H.InPi r (X \ fromLocal X S) := by
  rw [← pda_FL_image_sdiff]
  refine pda_inPi_transfer (H.toGraph X).toM H (pdaFL X) (pdaEL H X) (pda_FL_injective X)
    (pda_EL_injective H X) (fun i => pda_toGraph_ends H X i) (univ \ S) (fun e he => ?_) r
  exact pda_toGraph_surj H X e (fun v hv => image_subset_image (subset_univ _) (he v hv))

/-- `|fromLocal X S| = |S|`.
Proof: `unfold fromLocal`; `Finset.card_image_of_injective` with
`pda_FL_injective` (`fromLocal` is `S.image (pdaFL X)` by definition). -/
theorem pda_fromLocal_card (X : Finset V) (S : Finset (Fin X.card)) :
    (fromLocal X S).card = S.card := by
  exact Finset.card_image_of_injective S (pda_FL_injective X)

-- proof of `pda_fromLocal_subset` by claude-haiku (fallback, compile round 1)
/-- `fromLocal X S ⊆ X`.
Proof: `unfold fromLocal`; an element is `(X.equivFin.symm i).1 ∈ X`. -/
theorem pda_fromLocal_subset (X : Finset V) (S : Finset (Fin X.card)) : fromLocal X S ⊆ X := by
  intro v hv
  unfold fromLocal at hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact (X.equivFin.symm i).2

-- proof of `pda_fromLocal_toLocal` by claude-haiku (fallback, compile round 1)
/-- `fromLocal X (toLocal X Y) = Y` for `Y ⊆ X`.
Proof: `ext v`; `simp [fromLocal, toLocal]`; `Equiv.symm_apply_apply`. -/
theorem pda_fromLocal_toLocal (X Y : Finset V) (hYX : Y ⊆ X) : fromLocal X (toLocal X Y) = Y := by
  ext v
  constructor
  · intro hv
    unfold fromLocal at hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    unfold toLocal at hi
    obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp hi
    have hfilt := (Finset.mem_filter.mp ha).2
    rw [← hai, Equiv.symm_apply_apply]
    exact hfilt
  · intro hv
    unfold fromLocal
    refine Finset.mem_image.mpr ⟨X.equivFin ⟨v, hYX hv⟩, ?_, ?_⟩
    · unfold toLocal
      exact Finset.mem_image.mpr ⟨⟨v, hYX hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩, rfl⟩
    · simp only [Equiv.symm_apply_apply]

-- proof of `pda_toLocal_card` by claude-haiku (fallback, compile round 1)
/-- `|toLocal X Y| = |Y|` for `Y ⊆ X`.
Proof: `pda_fromLocal_card` and `pda_fromLocal_toLocal`. -/
theorem pda_toLocal_card (X Y : Finset V) (hYX : Y ⊆ X) : (toLocal X Y).card = Y.card := by
  have h := pda_fromLocal_card X (toLocal X Y)
  rw [pda_fromLocal_toLocal X Y hYX] at h
  exact h.symm

-- proof of `pda_toLocal_meets` by claude-haiku (fallback, compile round 1)
/-- A local set `S` meets `toLocal X Q` iff `fromLocal X S` meets `Q`.
Proof: `simp [toLocal, fromLocal]`; an element of `toLocal X Q` is
`X.equivFin ⟨w, hw⟩` with `w ∈ Q`; `Equiv.symm_apply_apply` and
`Equiv.apply_symm_apply` translate in both directions. -/
theorem pda_toLocal_meets (X Q : Finset V) (S : Finset (Fin X.card)) :
    (∃ v ∈ toLocal X Q, v ∈ S) ↔ ∃ v ∈ Q, v ∈ fromLocal X S := by
  constructor
  · rintro ⟨i, hi, hiS⟩
    unfold toLocal at hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨a.1, (Finset.mem_filter.mp ha).2, ?_⟩
    unfold fromLocal
    exact Finset.mem_image.mpr ⟨_, hiS, by rw [Equiv.symm_apply_apply]⟩
  · rintro ⟨w, hw, hwS⟩
    have hwX : w ∈ X := pda_fromLocal_subset X S hwS
    refine ⟨X.equivFin ⟨w, hwX⟩, ?_, ?_⟩
    · unfold toLocal
      exact Finset.mem_image.mpr ⟨⟨w, hwX⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw⟩, rfl⟩
    · unfold fromLocal at hwS
      obtain ⟨i, hiS, hi⟩ := Finset.mem_image.mp hwS
      have hsym : X.equivFin.symm i = ⟨w, hwX⟩ := Subtype.ext hi
      rw [← hsym, Equiv.apply_symm_apply]
      exact hiS

-- proof of `pda_toLocal_card_le` by claude-haiku (fallback, compile round 1)
/-- `|toLocal X Q| ≤ |Q|`.
Proof: `unfold toLocal`; `card_image_le` and the filter of `X.attach` injects
into `Q` by `Subtype.val` (`Finset.card_le_card_of_injOn`). -/
theorem pda_toLocal_card_le (X Q : Finset V) : (toLocal X Q).card ≤ Q.card := by
  unfold toLocal
  refine Finset.card_image_le.trans ?_
  refine Finset.card_le_card_of_injOn (fun v : {x // x ∈ X} => v.1) ?_ ?_
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · exact Subtype.val_injective.injOn

end Renumber

/-! ## Counting -/

section Counting

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

-- proof of `pda_family_card_le` by claude-haiku (fallback, compile round 3)
/-- The family `F(G, B)` has at most `(|V| + |E| + 1)^3` sets.
Proof: `unfold MGraph.family`; `card_union_le` twice. (C1): `card_biUnion_le`
over `outComps U B` (at most `|V|` sets, `card_image_le`, `card_le_univ`)
of `card_image_le` of a filter of `NB ×ˢ NB` (`≤ |V|^2`); (C2): at most
`|V| * |V|`; (C3): `card_image_le`, at most `|E|`. Then
`|V|^3 + |V|^2 + |E| ≤ (|V| + |E| + 1)^3` by `nlinarith`/`ring_nf` with
`Nat.pow_le_pow_left`. -/
theorem pda_family_card_le (H : MGraph V E) (U B : Finset V) :
    (H.family U B).card ≤ (Fintype.card V + Fintype.card E + 1) ^ 3 := by
  unfold MGraph.family
  have hV : ∀ s : Finset V, s.card ≤ Fintype.card V := fun s => Finset.card_le_univ s
  have hE : ∀ s : Finset E, s.card ≤ Fintype.card E := fun s => Finset.card_le_univ s
  have hout : (H.outComps U B).card ≤ Fintype.card V := by
    unfold MGraph.outComps
    exact Finset.card_image_le.trans (hV _)
  have hu : ∀ A B C : Finset (Finset (FSym V E)),
      (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := fun A B C =>
    (Finset.card_union_le (A ∪ B) C).trans
      (add_le_add (Finset.card_union_le A B) le_rfl)
  refine (hu _ _ _).trans ?_
  refine (add_le_add (add_le_add ?_ ?_) ?_ :
    _ ≤ Fintype.card V * (Fintype.card V * Fintype.card V) + Fintype.card V * Fintype.card V
      + Fintype.card E).trans ?_
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card V * Fintype.card V) ?_).trans ?_
    · intro T _
      refine Finset.card_image_le.trans ?_
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hV _) (hV _)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul hout le_rfl
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card V) ?_).trans ?_
    · intro T _
      refine Finset.card_image_le.trans ?_
      exact (Finset.card_filter_le _ _).trans (hV _)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul hout le_rfl
  · exact Finset.card_image_le.trans (hE _)
  · nlinarith [Nat.zero_le (Fintype.card V * Fintype.card E),
      Nat.zero_le (Fintype.card V * Fintype.card V * Fintype.card E),
      Nat.zero_le (Fintype.card V * Fintype.card E * Fintype.card E),
      Nat.zero_le (Fintype.card E * Fintype.card E),
      Nat.zero_le (Fintype.card E * Fintype.card E * Fintype.card E),
      Nat.zero_le (Fintype.card V * Fintype.card V * Fintype.card V),
      Nat.zero_le (Fintype.card V * Fintype.card V), Nat.zero_le (Fintype.card V),
      Nat.zero_le (Fintype.card E)]

-- proof of `pda_biUnion_card_le` by claude-haiku (fallback, compile round 1)
/-- The symbols of a family of sets with at most three elements are at most
three times the number of sets.
Proof: `card_biUnion_le`, then `Finset.sum_le_card_nsmul`. -/
theorem pda_biUnion_card_le {σ : Type} [DecidableEq σ] (F : Finset (Finset σ))
    (hF : ∀ A ∈ F, A.card ≤ 3) : (F.biUnion id).card ≤ 3 * F.card := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 3 ?_).trans ?_
  · intro A hA
    exact hF A hA
  · rw [smul_eq_mul]
    exact le_of_eq (Nat.mul_comm _ _)

-- proof of `pda_hits_card_le` by claude-haiku (fallback, compile round 2)
/-- A family hit by `X` in which every symbol lies in at most `c` sets has at
most `|X| c` sets.
Proof: `F ⊆ X.biUnion (fun x => F.filter (x ∈ ·))` (each set contains a symbol
of `X`, `hX`); `card_le_card`, `card_biUnion_le`, `Finset.sum_le_card_nsmul`. -/
theorem pda_hits_card_le {σ : Type} [DecidableEq σ] (F : Finset (Finset σ)) (X : Finset σ)
    (c : ℕ) (hX : HitsAll X F) (hc : ∀ x : σ, (F.filter (fun A => x ∈ A)).card ≤ c) :
    F.card ≤ X.card * c := by
  have hsub : F ⊆ X.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
    intro A hA
    obtain ⟨y, hyA, hyX⟩ := hX A hA
    exact Finset.mem_biUnion.mpr ⟨y, hyX, Finset.mem_filter.mpr ⟨hA, hyA⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ c (fun x _ => hc x)).trans ?_
  rw [smul_eq_mul]

-- proof of `pda_vertsG'_card` by claude-haiku (fallback, compile round 1)
/-- The vertices of `G'`: `|V(G')| ≤ |B| + Σ_{kept T} |T|`.
Proof: `unfold MGraph.vertsG'`; `card_union_le` and `card_biUnion_le`. -/
theorem pda_vertsG'_card (H : MGraph V E) (U B : Finset V) (F' : Finset (Finset (FSym V E))) :
    (H.vertsG' U B F').card ≤ B.card + ∑ T ∈ H.keptComps U B F', T.card := by
  unfold MGraph.vertsG'
  refine (Finset.card_union_le _ _).trans ?_
  exact add_le_add le_rfl Finset.card_biUnion_le

-- proof of `pda_edgesG'_card` by claude-haiku (fallback, compile round 1)
/-- The edges of `G'` inside any vertex set: at most the kept core edges plus,
for each kept component, its edges and attachment edges.
Proof: the edges of `G'` are a subtype of `edgesG'`, so
`card ≤ Fintype.card {e // e ∈ H.edgesG' U B F'} = (H.edgesG' U B F').card`
(`card_le_univ`, `Fintype.card_coe`); `unfold MGraph.edgesG'`; `card_union_le`,
`card_biUnion_le`, `card_union_le`. -/
theorem pda_edgesG'_card (H : MGraph V E) (U B : Finset V) (F' : Finset (Finset (FSym V E)))
    (Y : Finset V) :
    ((H.G' U B F').edgesIn Y).card ≤ (H.keptCore B F').card +
      ∑ T ∈ H.keptComps U B F', ((H.edgesIn T).card + (H.edgesBetween T B).card) := by
  have h1 : ((H.G' U B F').edgesIn Y).card ≤ (H.edgesG' U B F').card := by
    refine Finset.card_le_card_of_injOn (fun e : {e // e ∈ H.edgesG' U B F'} => e.1) ?_ ?_
    · intro e _
      exact e.2
    · exact Subtype.val_injective.injOn
  refine h1.trans ?_
  unfold MGraph.edgesG'
  refine (Finset.card_union_le _ _).trans ?_
  refine add_le_add le_rfl ?_
  refine Finset.card_biUnion_le.trans ?_
  refine Finset.sum_le_sum ?_
  intro T _
  exact Finset.card_union_le _ _

end Counting

/-! ## Tape probabilities -/

-- proof of `pda_tapeProb_indep` by claude-haiku (fallback, compile round 4)
/-- Independence on tapes as a product of probabilities: if `E₁` depends only
on the addresses in `s` and `E₂` only on the others, then
`P(E₁ ∧ E₂) = P(E₁) P(E₂)`.
Proof: `rtr_card_indep` gives
`|E₁ ∧ E₂| · |Tape| = |E₁| · |E₂|`; unfold `tapeProb`; `rtr_card_tape_pos`;
`field_simp`; cast the identity with `exact_mod_cast`. -/
theorem pda_tapeProb_indep {T : ℕ} (s : Finset ℕ) (E₁ E₂ : Tape T → Prop)
    (h₁ : ∀ ρ ρ' : Tape T, (∀ p ∈ s, ∀ n, readTape ρ p n = readTape ρ' p n) → (E₁ ρ ↔ E₁ ρ'))
    (h₂ : ∀ ρ ρ' : Tape T, (∀ p, p ∉ s → ∀ n, readTape ρ p n = readTape ρ' p n) →
      (E₂ ρ ↔ E₂ ρ')) :
    tapeProb T (fun ρ => E₁ ρ ∧ E₂ ρ) = tapeProb T E₁ * tapeProb T E₂ := by
  classical
  unfold tapeProb
  have hc := rtr_card_indep s E₁ E₂ h₁ h₂
  have hpos := rtr_card_tape_pos T
  have hposR : (0 : ℝ) < (Fintype.card (Tape T) : ℝ) := by exact_mod_cast hpos
  try simp only [Finset.filter_congr_decidable] at hc ⊢
  have hc' : ((univ.filter (fun ρ => E₁ ρ ∧ E₂ ρ)).card : ℝ) * (Fintype.card (Tape T) : ℝ) =
      ((univ.filter E₁).card : ℝ) * ((univ.filter E₂).card : ℝ) := by
    exact_mod_cast hc
  rw [div_mul_div_comm, div_eq_div_iff hposR.ne' (by positivity), ← hc', mul_assoc]
  congr!

/-- An address outside the tape reads `0` on every tape, so two tapes agree there.
Proof: `unfold readTape`; both `dif_neg` (`p < T` fails). -/
theorem pda_readTape_out {T : ℕ} (ρ ρ' : Tape T) (p n : ℕ) (hp : ¬ p < T) :
    readTape ρ p n = readTape ρ' p n := by
  unfold readTape
  simp [hp]

/-! ## Real arithmetic -/

-- proof of `pda_sfun_ge_one` by claude-haiku (fallback, compile round 1)
/-- `s(x) ≥ 1` for `x ≥ 0`.
Proof: `unfold sfun`; `Real.one_le_sqrt` (or `Real.le_sqrt`) from
`1 ≤ logb 2 (x + 2)` (`Real.le_logb_iff_rpow_le`, `2^1 ≤ x + 2`). -/
theorem pda_sfun_ge_one (x : ℝ) (hx : 0 ≤ x) : 1 ≤ sfun x := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (x + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    rw [Real.rpow_one]
    linarith
  unfold sfun
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (Real.logb 2 (x + 2)) := Real.sqrt_le_sqrt h1

-- proof of `pda_sfun_mono` by claude-haiku (fallback, compile round 1)
/-- `s` is monotone on `[0, ∞)`.
Proof: `unfold sfun`; `Real.sqrt_le_sqrt`; `Real.logb_le_logb_of_le`
(base `2 > 1`, `0 < x + 2`). -/
theorem pda_sfun_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : sfun x ≤ sfun y := by
  unfold sfun
  apply Real.sqrt_le_sqrt
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

-- proof of `pda_sfun_le` by claude-haiku (fallback, compile round 1)
/-- `s(x) ≤ x + 2` for `x ≥ 0`.
Proof: `unfold sfun`; `logb 2 (x + 2) ≤ x + 2` (`Real.logb_le_iff_le_rpow` and
`x + 2 ≤ 2^(x+2)`, e.g. `Real.add_one_le_exp`-style or `Real.rpow` bounds via
`one_add_mul_le_pow`), and `√y ≤ y` for `y ≥ 1` (`Real.sqrt_le_left` /
`Real.sqrt_le_self`); or `√y ≤ y + 2` via `Real.sqrt_le_sqrt` and
`Real.sqrt_le_iff`. -/
theorem pda_sfun_le (x : ℝ) (hx : 0 ≤ x) : sfun x ≤ x + 2 := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlogy : Real.log (x + 2) ≤ x + 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x + 2 by linarith)
    linarith
  have hlb : Real.logb 2 (x + 2) ≤ 2 * x + 3 := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hlog2.le), hlogy, hlog2]
  have h1 : (1 : ℝ) ≤ Real.logb 2 (x + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    rw [Real.rpow_one]
    linarith
  unfold sfun
  have hs : Real.sqrt (Real.logb 2 (x + 2)) ≤ (Real.logb 2 (x + 2) + 1) / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ Real.logb 2 (x + 2) by linarith),
      Real.sqrt_nonneg (Real.logb 2 (x + 2)), sq_nonneg (Real.sqrt (Real.logb 2 (x + 2)) - 1)]
  linarith

-- proof of `pda_exp_le_two_rpow` by claude-haiku (fallback, compile round 1)
/-- `e^y ≤ 2^{2y}` for `y ≥ 0` (as `e ≤ 4`).
Proof: `2^{2y} = 4^y = exp(y log 4)` (`Real.rpow_def_of_pos`), and
`1 ≤ log 4` (`Real.le_log_iff_exp_le`, `exp 1 ≤ 4` from
`Real.exp_one_lt_d9`); `Real.exp_le_exp`, `nlinarith`. -/
theorem pda_exp_le_two_rpow (y : ℝ) (hy : 0 ≤ y) : Real.exp y ≤ (2 : ℝ) ^ (2 * y) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have h2 : (2 : ℝ) ^ (2 * y) = Real.exp (Real.log 2 * (2 * y)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  rw [h2]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hlog2.le)]

-- proof of `pda_const_le_pow` by claude-haiku (fallback, compile round 2)
/-- A natural number is at most `P^c` for `P ≥ 2`.
Proof: `c < 2^c` (`Nat.lt_two_pow_self`, cast) and `2^c ≤ P^c`
(`pow_le_pow_left₀`). -/
theorem pda_const_le_pow (P : ℝ) (hP : 2 ≤ P) (c : ℕ) : (c : ℝ) ≤ P ^ c := by
  have h1 : c < 2 ^ c := Nat.lt_two_pow_self
  have h2 : (c : ℝ) < (2 : ℝ) ^ c := by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ c ≤ P ^ c := pow_le_pow_left₀ (by norm_num) hP c
  linarith

-- proof of `pda_bnd_add` by claude-haiku (fallback, compile round 1)
/-- The bound shape `2^{a x} P^b`, sums: two such bounds add up to one with
the exponents summed (plus one on `P`), when `x ≥ 0` and `P ≥ 2`.
Proof: each term is at most `2^{(a+c) x} P^{b+d}` (`Real.rpow_le_rpow_of_exponent_le`,
`pow_le_pow_right₀`), so the sum is at most `2 · 2^{(a+c)x} P^{b+d} ≤
2^{(a+c)x} P^{b+d+1}`; `nlinarith` with positivity. -/
theorem pda_bnd_add (x P : ℝ) (hx : 0 ≤ x) (hP : 2 ≤ P) (a b c d : ℕ) (u w : ℝ)
    (hu : u ≤ (2 : ℝ) ^ ((a : ℝ) * x) * P ^ b) (hw : w ≤ (2 : ℝ) ^ ((c : ℝ) * x) * P ^ d) :
    u + w ≤ (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) * P ^ (b + d + 1) := by
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hx1 : (a : ℝ) * x ≤ ((a + c : ℕ) : ℝ) * x := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hx]
  have hx2 : (c : ℝ) * x ≤ ((a + c : ℕ) : ℝ) * x := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hx]
  have hA : (2 : ℝ) ^ ((a : ℝ) * x) ≤ (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1
  have hA' : (2 : ℝ) ^ ((c : ℝ) * x) ≤ (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hx2
  have hB : P ^ b ≤ P ^ (b + d) := pow_le_pow_right₀ (by linarith) (Nat.le_add_right b d)
  have hC : P ^ d ≤ P ^ (b + d) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left d b)
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) := by positivity
  have hPb : (0 : ℝ) ≤ P ^ (b + d) := pow_nonneg hP0 _
  have hu' : u ≤ (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) * P ^ (b + d) :=
    hu.trans (mul_le_mul hA hB (pow_nonneg hP0 b) h2pos)
  have hw' : w ≤ (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) * P ^ (b + d) :=
    hw.trans (mul_le_mul hA' hC (pow_nonneg hP0 d) h2pos)
  rw [pow_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr hP) (mul_nonneg h2pos hPb)]

-- proof of `pda_bnd_mul` by claude-haiku (fallback, compile round 1)
/-- The bound shape `2^{a x} P^b`, products (for non-negative factors).
Proof: `mul_le_mul hu hw` (with `0 ≤ w`, `0 ≤ 2^{a x} P^b`), then
`Real.rpow_add`, `pow_add`, `push_cast`, `ring_nf`. -/
theorem pda_bnd_mul (x P : ℝ) (hP : 0 ≤ P) (a b c d : ℕ) (u w : ℝ) (hu0 : 0 ≤ u) (hw0 : 0 ≤ w)
    (hu : u ≤ (2 : ℝ) ^ ((a : ℝ) * x) * P ^ b) (hw : w ≤ (2 : ℝ) ^ ((c : ℝ) * x) * P ^ d) :
    u * w ≤ (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) * P ^ (b + d) := by
  have e : (2 : ℝ) ^ ((a : ℝ) * x) * (2 : ℝ) ^ ((c : ℝ) * x) =
      (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  calc u * w ≤ ((2 : ℝ) ^ ((a : ℝ) * x) * P ^ b) * ((2 : ℝ) ^ ((c : ℝ) * x) * P ^ d) :=
        mul_le_mul hu hw hw0 (hu0.trans hu)
    _ = ((2 : ℝ) ^ ((a : ℝ) * x) * (2 : ℝ) ^ ((c : ℝ) * x)) * (P ^ b * P ^ d) := by ring
    _ = (2 : ℝ) ^ (((a + c : ℕ) : ℝ) * x) * P ^ (b + d) := by rw [e, pow_add]

-- proof of `pda_bnd_mono` by claude-haiku (fallback, compile round 1)
/-- The bound shape `2^{a x} P^b` is monotone in `a` and `b` (`x ≥ 0`, `P ≥ 1`).
Proof: `mul_le_mul` of `Real.rpow_le_rpow_of_exponent_le` (`1 ≤ 2`,
`a x ≤ a' x`) and `pow_le_pow_right₀`; positivity. -/
theorem pda_bnd_mono (x P : ℝ) (hx : 0 ≤ x) (hP : 1 ≤ P) (a b a' b' : ℕ) (ha : a ≤ a')
    (hb : b ≤ b') :
    (2 : ℝ) ^ ((a : ℝ) * x) * P ^ b ≤ (2 : ℝ) ^ ((a' : ℝ) * x) * P ^ b' := by
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hax : (a : ℝ) * x ≤ (a' : ℝ) * x :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hx
  have hA : (2 : ℝ) ^ ((a : ℝ) * x) ≤ (2 : ℝ) ^ ((a' : ℝ) * x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hax
  have hB : P ^ b ≤ P ^ b' := pow_le_pow_right₀ hP hb
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((a' : ℝ) * x) := by positivity
  exact mul_le_mul hA hB (pow_nonneg hP0 b) h2pos

end SubexpDeletion
