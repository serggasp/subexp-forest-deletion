module

public import SubexpDeletion.RPVC
public import SubexpDeletion.PvcMain

@[expose] public section

/-!
# Helper lemmas for `cor:rpvc` (`RPVC.lean`): graph, finset and real facts

* `r`-paths for `r = 3` versus `IsP3Cover` (`rpvIsRPath_three_*`).
* The family `rpathFamily`: membership, uniformity, length and hitting
  (`rpvFamily_*`, `rpvImage_*`).
* `hsExp` is non-negative, and the bookkeeping of the final bound
  `2^{C hsExp k} (S + 2)^C` (`rpvBound_*`, `rpvHs_term_le`).

Reused (proved) from `PvcMain.lean`: `one_le_log_add16`, `satExp_nonneg`,
`nat_le_pow_add_two`. Reused from `Cost.lean`: `gWW_nonneg`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

namespace Graph

/-! ## Paths on three vertices -/

-- proof of `rpvIsRPath_three_adj` by claude-haiku (fallback, compile round 1)
/-- An `r`-path for `r = 3` gives the `IsP3Cover` pattern.
Proof: `h.2 0 (by omega)` gives `G.Adj (p 0) (p 1)` and `h.2 1 (by omega)`
gives `G.Adj (p 1) (p 2)` (the `Fin` literals agree with `⟨0, _⟩` etc. by
`rfl`); `p 0 ≠ p 2` from `h.1.ne (by decide)`. -/
theorem rpvIsRPath_three_adj (G : Graph) (p : Fin 3 → Fin G.n) (h : G.IsRPath 3 p) :
    G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧ p 0 ≠ p 2 := by
  obtain ⟨hinj, hadj⟩ := h
  refine ⟨hadj 0 (by omega), hadj 1 (by omega), ?_⟩
  intro heq
  have h02 : (0 : Fin 3) = 2 := hinj heq
  exact absurd h02 (by decide)

/-- Conversely, a pattern `u – v – w` with `u ≠ w` gives the 3-path `![u, v, w]`.
Proof: injectivity: `u ≠ v` and `v ≠ w` from `huv.1`, `hvw.1`, and `u ≠ w`;
use `Fin.forall_fin_succ`/`decide` on pairs `i j : Fin 3` (e.g. `intro i j;
fin_cases i <;> fin_cases j <;> simp_all`, using `Ne.symm` where needed).
Adjacency: for `i + 1 < 3`, `i = 0` or `i = 1` (`interval_cases i`), then
`simpa` with `Matrix.cons_val_*`. -/
theorem rpvIsRPath_three_mk (G : Graph) (u v w : Fin G.n) (huv : G.Adj u v) (hvw : G.Adj v w)
    (huw : u ≠ w) : G.IsRPath 3 ![u, v, w] := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have h1 := huv.1
    have h2 := hvw.1
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i hi
    have : i < 2 := by omega
    interval_cases i <;> simpa

-- proof of `rpvExists_fin_three` by claude-haiku (fallback, compile round 2)
/-- A 3-path is hit iff one of its three vertices is in `S`.
Proof: `Fin.exists_fin_succ` (or `constructor`; `rintro ⟨i, hi⟩; fin_cases i`). -/
theorem rpvExists_fin_three {α : Type*} (p : Fin 3 → α) (S : Finset α) :
    (∃ i, p i ∈ S) ↔ p 0 ∈ S ∨ p 1 ∈ S ∨ p 2 ∈ S := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

-- proof of `rpvCover_three_mp` by claude-haiku (fallback, compile round 2)
/-- `IsRPathCover 3 ⇒ IsP3Cover`. Proof: given the pattern `u v w`, apply the
cover to `![u, v, w]` (`rpvIsRPath_three_mk`) and rewrite the witness with
`rpvExists_fin_three`; `![u, v, w] 0 = u` etc. hold by `rfl`/`simp`. -/
theorem rpvCover_three_mp (G : Graph) (S : Finset (Fin G.n)) (h : G.IsRPathCover 3 S) :
    G.IsP3Cover S := by
  intro u v w huv hvw huw
  exact (rpvExists_fin_three ![u, v, w] S).mp (h _ (rpvIsRPath_three_mk G u v w huv hvw huw))

-- proof of `rpvCover_three_mpr` by claude-haiku (fallback, compile round 2)
/-- `IsP3Cover ⇒ IsRPathCover 3`. Proof: for a 3-path `p`, `rpvIsRPath_three_adj`
gives the pattern `p 0, p 1, p 2`; `h` gives a vertex in `S`; conclude with
`rpvExists_fin_three`. -/
theorem rpvCover_three_mpr (G : Graph) (S : Finset (Fin G.n)) (h : G.IsP3Cover S) :
    G.IsRPathCover 3 S := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := rpvIsRPath_three_adj G p hp
  exact (rpvExists_fin_three p S).mpr (h (p 0) (p 1) (p 2) h1 h2 h3)

/-! ## The family of `r`-paths -/

open Classical in
/-- Membership in `rpathFamily`. Proof: `unfold rpathFamily`, then `List.mem_map`,
`Finset.mem_toList`, `Finset.mem_filter`, `Finset.mem_univ`; `simp` should do it. -/
theorem rpvFamily_mem (G : Graph) (r : ℕ) (s : Finset (Fin G.n)) :
    s ∈ G.rpathFamily r ↔ ∃ p, G.IsRPath r p ∧ univ.image p = s := by
  classical
  unfold Graph.rpathFamily
  simp

-- proof of `rpvImage_card_of_injective` by claude-haiku (fallback, compile round 2)
/-- The image of an injective map `Fin r → β` has `r` elements.
Proof: `Finset.card_image_of_injective`, `Finset.card_univ`, `Fintype.card_fin`. -/
theorem rpvImage_card_of_injective {β : Type*} [DecidableEq β] {r : ℕ} (p : Fin r → β)
    (hp : Function.Injective p) : (univ.image p).card = r := by
  rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]

-- proof of `rpvFamily_length_eq` by claude-haiku (fallback, compile round 2)
open Classical in
/-- The length of `rpathFamily` is the number of `r`-paths.
Proof: `unfold rpathFamily`; `List.length_map`, `Finset.length_toList`. -/
theorem rpvFamily_length_eq (G : Graph) (r : ℕ) :
    (G.rpathFamily r).length = ((univ : Finset (Fin r → Fin G.n)).filter (G.IsRPath r)).card := by
  unfold rpathFamily
  rw [List.length_map, Finset.length_toList]

-- proof of `rpvFilter_card_le` by claude-haiku (fallback, compile round 2)
open Classical in
/-- At most `n^r` sequences `Fin r → Fin n` at all.
Proof: `Finset.card_filter_le`, then `Finset.card_univ`, `Fintype.card_fun`
(or `Fintype.card_pi`), `Fintype.card_fin`. -/
theorem rpvFilter_card_le (G : Graph) (r : ℕ) :
    ((univ : Finset (Fin r → Fin G.n)).filter (G.IsRPath r)).card ≤ G.n ^ r := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

-- proof of `rpvInter_image_nonempty` by claude-haiku (fallback, compile round 2)
/-- `S` meets the vertex set of `p` iff some `p i ∈ S`.
Proof: `Finset.Nonempty`, `Finset.mem_inter`, `Finset.mem_image`; both directions
by `rintro`/`exact ⟨_, _, _⟩`. -/
theorem rpvInter_image_nonempty {β : Type*} [DecidableEq β] {r : ℕ} (S : Finset β)
    (p : Fin r → β) : (S ∩ univ.image p).Nonempty ↔ ∃ i, p i ∈ S := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx.2
    exact ⟨i, by rw [hi]; exact hx.1⟩
  · rintro ⟨i, hi⟩
    exact ⟨p i, Finset.mem_inter.mpr ⟨hi, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩⟩

end Graph

/-! ## The exponent `hsExp` -/

-- proof of `rpvLoglog_nonneg` by claude-haiku (fallback, compile round 3)
/-- `log log (x + 16) ≥ 0` for `x ≥ 0`: `Real.log_nonneg (one_le_log_add16 hx)`. -/
theorem rpvLoglog_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (Real.log (x + 16)) := by
  exact Real.log_nonneg (one_le_log_add16 hx)

-- proof of `rpvHsExp_nonneg` by claude-haiku (fallback, compile round 2)
/-- `hsExp x ≥ 0` for `x ≥ 0`: `unfold hsExp`, `mul_nonneg (satExp_nonneg hx)
(rpvLoglog_nonneg hx)`. -/
theorem rpvHsExp_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hsExp x := by
  unfold hsExp
  exact mul_nonneg (satExp_nonneg hx) (rpvLoglog_nonneg hx)

-- proof of `rpvOne_le_two_rpow` by claude-haiku (fallback, compile round 2)
/-- `2^(C hsExp k) ≥ 1`: `Real.one_le_rpow (by norm_num)` with
`mul_nonneg (Nat.cast_nonneg C) (rpvHsExp_nonneg (Nat.cast_nonneg k))`. -/
theorem rpvOne_le_two_rpow (C k : ℕ) : (1 : ℝ) ≤ 2 ^ ((C : ℝ) * hsExp k) := by
  apply Real.one_le_rpow (by norm_num)
  exact mul_nonneg (Nat.cast_nonneg C) (rpvHsExp_nonneg (Nat.cast_nonneg k))

-- proof of `rpvBound_mono` by claude-haiku (fallback, compile round 2)
/-- The final bound is monotone in the constant; copy the proof of `bound_mono`
(`PvcMain.lean`) with `rpvHsExp_nonneg` in place of `satExp_nonneg`. -/
theorem rpvBound_mono {C C' : ℕ} (h : C ≤ C') (S k : ℕ) :
    (2 : ℝ) ^ (C * hsExp k) * ((S : ℝ) + 2) ^ C ≤ 2 ^ (C' * hsExp k) * ((S : ℝ) + 2) ^ C' := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hs : 0 ≤ hsExp (k : ℝ) := rpvHsExp_nonneg (Nat.cast_nonneg k)
  have hA : (2:ℝ) ^ ((C:ℝ) * hsExp k) ≤ 2 ^ ((C':ℝ) * hsExp k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs)
  have hB : ((S:ℝ) + 2) ^ C ≤ ((S:ℝ) + 2) ^ C' :=
    pow_le_pow_right₀ (by linarith) h
  have hA0 : (0:ℝ) ≤ (2:ℝ) ^ ((C:ℝ) * hsExp k) := Real.rpow_nonneg (by norm_num) _
  have hB0 : (0:ℝ) ≤ ((S:ℝ) + 2) ^ C := pow_nonneg (by linarith) _
  exact mul_le_mul hA hB hB0 (le_trans hA0 hA)

-- proof of `rpvPoly_le_bound` by claude-haiku (fallback, compile round 2)
/-- A polynomial is below the bound; copy the proof of `poly_le_bound`
(`PvcMain.lean`) with `rpvOne_le_two_rpow`. -/
theorem rpvPoly_le_bound {e P : ℕ} (h : e ≤ P) (S k : ℕ) :
    ((S : ℝ) + 2) ^ e ≤ 2 ^ (P * hsExp k) * ((S : ℝ) + 2) ^ P := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have h1 : ((S : ℝ) + 2) ^ e ≤ ((S : ℝ) + 2) ^ P := pow_le_pow_right₀ (by linarith) h
  have h2 : (1:ℝ) ≤ 2 ^ ((P : ℝ) * hsExp k) :=
    rpvOne_le_two_rpow P k
  have h3 : (0:ℝ) ≤ ((S : ℝ) + 2) ^ P := pow_nonneg (by linarith) _
  calc ((S : ℝ) + 2) ^ e ≤ ((S : ℝ) + 2) ^ P := h1
    _ = 1 * ((S : ℝ) + 2) ^ P := (one_mul _).symm
    _ ≤ 2 ^ ((P : ℝ) * hsExp k) * ((S : ℝ) + 2) ^ P := mul_le_mul_of_nonneg_right h2 h3

-- proof of `rpvFour_mul_bound_le` by claude-haiku (fallback, compile round 2)
/-- Three terms fit in the bound with `P + 2`; copy the proof of
`four_mul_bound_le` (`PvcMain.lean`) with `rpvHsExp_nonneg`. -/
theorem rpvFour_mul_bound_le (P S k : ℕ) :
    4 * ((2 : ℝ) ^ (P * hsExp k) * ((S : ℝ) + 2) ^ P) ≤
      2 ^ ((P + 2 : ℕ) * hsExp k) * ((S : ℝ) + 2) ^ (P + 2) := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hs : 0 ≤ hsExp (k : ℝ) := rpvHsExp_nonneg (Nat.cast_nonneg k)
  have hA : (0:ℝ) ≤ 2 ^ ((P : ℝ) * hsExp k) := Real.rpow_nonneg (by norm_num) _
  have hB : (0:ℝ) ≤ ((S : ℝ) + 2) ^ P := pow_nonneg (by linarith) _
  have hD0 : (0:ℝ) ≤ ((S : ℝ) + 2) ^ 2 := by positivity
  have hsq : (4:ℝ) ≤ ((S : ℝ) + 2) ^ 2 := by nlinarith
  have hq : (1:ℝ) ≤ 2 ^ (2 * hsExp k) := Real.one_le_rpow (by norm_num) (by linarith)
  rw [show ((P + 2 : ℕ) : ℝ) * hsExp k = (P : ℝ) * hsExp k + 2 * hsExp k by push_cast; ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), pow_add]
  nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg hA hB),
    mul_le_mul_of_nonneg_right hq (mul_nonneg (mul_nonneg hA hB) hD0)]

-- proof of `rpvInput_le_nat` by claude-haiku (fallback, compile round 3)
/-- Natural-number bound on the size of the Hitting Set input:
`n + L + 2 ≤ (S + 2)^(r + 2)` if `n ≤ S` and `L ≤ n^r`.
Proof: with `Q = S + 2 ≥ 2`, `Q^r ≥ 1` (`Nat.one_le_pow`) and `n^r ≤ Q^r`
(`Nat.pow_le_pow_left`); `Q^(r+2) = Q^r · Q · Q ≥ Q^r · Q · 2 = Q^r Q + Q^r Q
≥ Q^r + Q ≥ L + n + 2` (`pow_succ`, `nlinarith`). -/
theorem rpvInput_le_nat {S n L r : ℕ} (hn : n ≤ S) (hL : L ≤ n ^ r) :
    n + L + 2 ≤ (S + 2) ^ (r + 2) := by
  have hQ : 1 ≤ (S + 2) ^ r := Nat.one_le_pow _ _ (by omega)
  have hn' : n ^ r ≤ (S + 2) ^ r := Nat.pow_le_pow_left (by omega) r
  have hQ2 : 2 ≤ S + 2 := by omega
  have hnQ : n + 2 ≤ S + 2 := by omega
  have key : (S + 2) ^ (r + 2) = (S + 2) ^ r * (S + 2) * (S + 2) := by ring
  rw [key]
  have hQQ : (S + 2) + 2 ≤ (S + 2) * (S + 2) := by nlinarith
  have h3 : (S + 2) ^ r * ((S + 2) + 2) ≤ (S + 2) ^ r * ((S + 2) * (S + 2)) :=
    Nat.mul_le_mul_left _ hQQ
  have h4 : (S + 2) ≤ (S + 2) ^ r * (S + 2) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith [h3, h4, hQ, hn', hL, hnQ]

-- proof of `rpvHs_term_le` by claude-haiku (fallback, compile round 2)
/-- The cost of the Hitting Set call fits in the bound: if `n ≤ S`, `L ≤ n^r`
and `Ch (r + 2) ≤ P`, then
`(n + L + 2)^Ch · 2^(Ch hsExp k) ≤ 2^(P hsExp k) (S + 2)^P`.
Proof: cast `rpvInput_le_nat` to `ℝ` (`exact_mod_cast`), raise to the power `Ch`
(`pow_le_pow_left₀`, `← pow_mul`) to get `≤ (S+2)^(Ch (r+2)) ≤ (S+2)^P`
(`pow_le_pow_right₀`); the exponential factor by `Real.rpow_le_rpow_of_exponent_le`
with `Ch ≤ P` (from `Ch ≤ Ch (r+2)`) and `rpvHsExp_nonneg`; combine with
`mul_le_mul` (`positivity` for non-negativity) after `mul_comm`. -/
theorem rpvHs_term_le {S n L r Ch P k : ℕ} (hn : n ≤ S) (hL : L ≤ n ^ r)
    (hP : Ch * (r + 2) ≤ P) :
    (((n : ℝ) + L + 2) ^ Ch * 2 ^ (Ch * hsExp k)) ≤ 2 ^ (P * hsExp k) * ((S : ℝ) + 2) ^ P := by
  have hnat : n + L + 2 ≤ (S + 2) ^ (r + 2) := rpvInput_le_nat hn hL
  have hcast : (n : ℝ) + L + 2 ≤ ((S : ℝ) + 2) ^ (r + 2) := by exact_mod_cast hnat
  have hpos : (0 : ℝ) ≤ (n : ℝ) + L + 2 := by positivity
  have hpow : ((n : ℝ) + L + 2) ^ Ch ≤ (((S : ℝ) + 2) ^ (r + 2)) ^ Ch :=
    pow_le_pow_left₀ hpos hcast Ch
  have hS1 : (1 : ℝ) ≤ (S : ℝ) + 2 := by
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    linarith
  have hexp_nat : (r + 2) * Ch ≤ P := by nlinarith
  have hpow2 : (((S : ℝ) + 2) ^ (r + 2)) ^ Ch ≤ ((S : ℝ) + 2) ^ P := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hS1 hexp_nat
  have hCP : Ch ≤ P := by nlinarith
  have hCPr : (Ch : ℝ) ≤ P := by exact_mod_cast hCP
  have hexp : (2 : ℝ) ^ ((Ch : ℝ) * hsExp k) ≤ 2 ^ ((P : ℝ) * hsExp k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hCPr (rpvHsExp_nonneg (Nat.cast_nonneg k)))
  have hA : ((n : ℝ) + L + 2) ^ Ch ≤ ((S : ℝ) + 2) ^ P := hpow.trans hpow2
  calc ((n : ℝ) + L + 2) ^ Ch * 2 ^ ((Ch : ℝ) * hsExp k)
      ≤ ((S : ℝ) + 2) ^ P * 2 ^ ((P : ℝ) * hsExp k) :=
        mul_le_mul hA hexp (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _)
    _ = 2 ^ ((P : ℝ) * hsExp k) * ((S : ℝ) + 2) ^ P := mul_comm _ _

end SubexpDeletion
