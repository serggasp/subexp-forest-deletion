module

public import SubexpDeletion.Compress

@[expose] public section

/-!
# Running time of the FVS algorithm

The constants `Cw`, `Cc`, `Cs` of an admissible model (`ww_cost`,
`ccl_cost`, `step_cost`) are bundled in `CostConsts`. One guess of
`tryGuesses` costs at most `guessCost`, one round of `upTo` at most
`roundCost`, and the whole algorithm is bounded by
`2^k · 2^{C g(k)} · (|I| + 2)^C` (`final_cost_bound`).

`gWW` is monotone on `[0, ∞)` (it is the product of the non-negative
monotone functions `x / √(log (x+16))` and `(log log (x+16))²`) and
`gWW (4x) ≤ 16 gWW x`.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

open FVSAlg

/-! ## Real-analysis facts about `gWW` -/

-- proof of `gWW_nonneg` by claude-haiku (fallback, compile round 1)
/-- `gWW x ≥ 0` for `x ≥ 0`: `log (x + 16) ≥ log 16 > 0`. -/
theorem gWW_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gWW x := by
  unfold gWW
  exact div_nonneg (mul_nonneg hx (sq_nonneg _)) (Real.sqrt_nonneg _)

-- proof of `loglog_sq_mono` by claude-haiku (fallback, compile round 1)
/-- `(log log (x + 16))²` is monotone on `[0, ∞)`: `log log` is monotone on
`[16, ∞)` and positive there (`log 16 > e > 1`). -/
theorem loglog_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log (x + 16)) ^ 2 ≤ Real.log (Real.log (y + 16)) ^ 2 := by
  have h1 : (1:ℝ) ≤ Real.log (x + 16) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h2 : (1:ℝ) ≤ Real.log (y + 16) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hm : Real.log (x + 16) ≤ Real.log (y + 16) :=
    Real.log_le_log (by linarith) (by linarith)
  have hll : Real.log (Real.log (x + 16)) ≤ Real.log (Real.log (y + 16)) :=
    Real.log_le_log (by linarith) hm
  have hn : 0 ≤ Real.log (Real.log (x + 16)) := Real.log_nonneg h1
  exact pow_le_pow_left₀ hn hll 2

-- proof of `div_sqrt_log_mono` by claude-haiku (fallback, compile round 2)
/-- `x / √(log (x + 16))` is monotone on `[0, ∞)`: its derivative is
`(2 L (x + 16) - x) / (2 L^{3/2} (x + 16)) > 0` with `L = log (x + 16) ≥ 1`. -/
theorem div_sqrt_log_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / Real.sqrt (Real.log (x + 16)) ≤ y / Real.sqrt (Real.log (y + 16)) := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div]
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  · have hy : 0 < y := by linarith
    have h1 : (1:ℝ) ≤ Real.log (x + 16) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hLy : Real.log (x + 16) ≤ Real.log (y + 16) :=
      Real.log_le_log (by linarith) (by linarith)
    have hLy0 : 0 ≤ Real.log (y + 16) := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = y / x := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by
      rw [ht, le_div_iff₀ hpos]; linarith
    have hyt : y = t * x := by
      rw [ht]; field_simp
    have htpos : (0:ℝ) < t := by linarith
    have hkey : Real.log (y + 16) ≤ Real.log t + Real.log (x + 16) := by
      rw [← Real.log_mul htpos.ne' (by linarith)]
      apply Real.log_le_log (by linarith)
      nlinarith
    have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
    have ht2 : 0 ≤ t ^ 2 - 1 := by nlinarith
    have hA : t - 1 ≤ (t ^ 2 - 1) * Real.log (x + 16) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 ht2]
    have hy2 : y ^ 2 = t ^ 2 * x ^ 2 := by rw [hyt]; ring
    have hsq : x ^ 2 * Real.log (y + 16) ≤ y ^ 2 * Real.log (x + 16) := by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log (y + 16) ≤ (t - 1) + Real.log (x + 16) by linarith) (sq_nonneg x),
        mul_le_mul_of_nonneg_left hA (sq_nonneg x)]
    have hsx : 0 < Real.sqrt (Real.log (x + 16)) := Real.sqrt_pos.mpr (by linarith)
    have hsy : 0 < Real.sqrt (Real.log (y + 16)) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ hsx hsy]
    have hA2 : (x * Real.sqrt (Real.log (y + 16))) ^ 2 = x ^ 2 * Real.log (y + 16) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hB2 : (y * Real.sqrt (Real.log (x + 16))) ^ 2 = y ^ 2 * Real.log (x + 16) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hA0 : 0 ≤ x * Real.sqrt (Real.log (y + 16)) := mul_nonneg hx (Real.sqrt_nonneg _)
    have hB0 : 0 ≤ y * Real.sqrt (Real.log (x + 16)) := mul_nonneg hy.le (Real.sqrt_nonneg _)
    nlinarith [hA2, hB2, hsq, hA0, hB0]

-- proof of `gWW_mono` by claude-haiku (fallback, compile round 1)
/-- `gWW` is monotone on `[0, ∞)`: it is the product of the two non-negative
monotone functions of `loglog_sq_mono` and `div_sqrt_log_mono`. -/
theorem gWW_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gWW x ≤ gWW y := by
  have key := mul_le_mul (div_sqrt_log_mono hx hxy) (loglog_sq_mono hx hxy) (sq_nonneg _)
    (div_nonneg (le_trans hx hxy) (Real.sqrt_nonneg _))
  calc gWW x = (x / Real.sqrt (Real.log (x + 16))) * Real.log (Real.log (x + 16)) ^ 2 := by
        unfold gWW; ring
    _ ≤ (y / Real.sqrt (Real.log (y + 16))) * Real.log (Real.log (y + 16)) ^ 2 := key
    _ = gWW y := by unfold gWW; ring

-- proof of `loglog_four_mul_le` by claude-haiku (fallback, compile round 1)
/-- `log log (4x + 16) ≤ 2 log log (x + 16)` for `x ≥ 0`:
`log (4x + 16) ≤ log 4 + log (x + 16) ≤ 2 log (x + 16)`, then
`log log (4x+16) ≤ log 2 + log log (x+16) ≤ 2 log log (x+16)` since
`log (x + 16) ≥ 2`. -/
theorem loglog_four_mul_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.log (4 * x + 16)) ≤ 2 * Real.log (Real.log (x + 16)) := by
  have he : Real.exp 2 < 16 := by
    have h := Real.exp_one_lt_d9
    have hpos := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have hL2 : 2 ≤ Real.log (x + 16) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hA1 : Real.log (4 * x + 16) ≤ Real.log (4 * (x + 16)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hA2 : Real.log (4 * (x + 16)) = Real.log 4 + Real.log (x + 16) :=
    Real.log_mul (by norm_num) (show (0:ℝ) < x + 16 by linarith).ne'
  have hA3 : Real.log 4 ≤ Real.log (x + 16) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hA : Real.log (4 * x + 16) ≤ 2 * Real.log (x + 16) := by linarith
  have hpos4 : 0 < Real.log (4 * x + 16) := Real.log_pos (by linarith)
  have hB1 : Real.log (Real.log (4 * x + 16)) ≤ Real.log (2 * Real.log (x + 16)) :=
    Real.log_le_log hpos4 hA
  have hB2 : Real.log (2 * Real.log (x + 16)) = Real.log 2 + Real.log (Real.log (x + 16)) :=
    Real.log_mul (by norm_num) (show (0:ℝ) < Real.log (x + 16) by linarith).ne'
  have hB3 : Real.log 2 ≤ Real.log (Real.log (x + 16)) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

-- proof of `gWW_four_mul_le` by claude-haiku (fallback, compile round 1)
/-- `gWW (4x) ≤ 16 gWW x` for `x ≥ 0`: the factor `4` from `x`, the factor
`4` from `loglog_four_mul_le` squared, and `√(log (4x+16)) ≥ √(log (x+16))`. -/
theorem gWW_four_mul_le {x : ℝ} (hx : 0 ≤ x) : gWW (4 * x) ≤ 16 * gWW x := by
  have hA : ∀ y : ℝ, 16 ≤ y → 1 ≤ Real.log y := by
    intro y hy
    have he : Real.exp 1 ≤ 16 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have h1 : Real.log (Real.exp 1) ≤ Real.log y :=
      Real.log_le_log (Real.exp_pos 1) (le_trans he hy)
    rwa [Real.log_exp] at h1
  have hlog1 : 1 ≤ Real.log (x + 16) := hA _ (by linarith)
  have hlog4 : 1 ≤ Real.log (4 * x + 16) := hA _ (by linarith)
  have hL0 : 0 ≤ Real.log (Real.log (4 * x + 16)) := Real.log_nonneg hlog4
  have hL0' : 0 ≤ Real.log (Real.log (x + 16)) := Real.log_nonneg hlog1
  have hL := loglog_four_mul_le hx
  have hsq : Real.log (Real.log (4 * x + 16)) ^ 2 ≤ 4 * Real.log (Real.log (x + 16)) ^ 2 := by
    have h2 := pow_le_pow_left₀ hL0 hL 2
    have h3 : (2 * Real.log (Real.log (x + 16))) ^ 2 = 4 * Real.log (Real.log (x + 16)) ^ 2 := by ring
    linarith
  have hlogle : Real.log (x + 16) ≤ Real.log (4 * x + 16) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsqrt : Real.sqrt (Real.log (x + 16)) ≤ Real.sqrt (Real.log (4 * x + 16)) :=
    Real.sqrt_le_sqrt hlogle
  have hspos : 0 < Real.sqrt (Real.log (x + 16)) := Real.sqrt_pos.mpr (by linarith)
  have hs4pos : 0 < Real.sqrt (Real.log (4 * x + 16)) := Real.sqrt_pos.mpr (by linarith)
  have hnum : 4 * x * Real.log (Real.log (4 * x + 16)) ^ 2
      ≤ 16 * (x * Real.log (Real.log (x + 16)) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0:ℝ) ≤ 4 * x)]
  have hxL : 0 ≤ x * Real.log (Real.log (x + 16)) ^ 2 := mul_nonneg hx (sq_nonneg _)
  have hfin : 4 * x * Real.log (Real.log (4 * x + 16)) ^ 2 / Real.sqrt (Real.log (4 * x + 16))
      ≤ 16 * (x * Real.log (Real.log (x + 16)) ^ 2) / Real.sqrt (Real.log (x + 16)) := by
    rw [div_le_div_iff₀ hs4pos hspos]
    have h1 := mul_le_mul_of_nonneg_right hnum hspos.le
    have h2 := mul_le_mul_of_nonneg_left hsqrt (by linarith : (0:ℝ) ≤ 16 * (x * Real.log (Real.log (x + 16)) ^ 2))
    nlinarith
  unfold gWW
  have e : 16 * (x * Real.log (Real.log (x + 16)) ^ 2 / Real.sqrt (Real.log (x + 16)))
      = 16 * (x * Real.log (Real.log (x + 16)) ^ 2) / Real.sqrt (Real.log (x + 16)) := by ring
  rw [e]
  exact hfin

/-! ## Cost constants and cost expressions -/

/-- The cost bounds of an admissible model with explicit constants
(`ww_cost`, `ccl_cost`, `step_cost` of `Admissible`). -/
structure CostConsts (M : Model FVSOps ℕ) (Cw Cc Cs : ℕ) : Prop where
  ww : ∀ (G : Graph) (U P : Finset (Fin G.n)), G.SimpleOn U → P ⊆ U →
    (M.cost (FVSOps.wuWang G U P) : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cw * 2 ^ (Cw * gWW U.card)
  ccl : ∀ (G : Graph) (U X : Finset (Fin G.n)) (k : ℕ), CCLPre G U X k →
    (M.cost (FVSOps.kernel G U X k) : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cc ∧
      ∀ K, M.evalQuery (FVSOps.kernel G U X k) = some K →
        (K.G'.size : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cc ∧
        ∀ S', (M.cost (FVSOps.lift G U X k K S') : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cc
  step : ∀ G : Graph, (M.cost (FVSOps.step G) : ℝ) ≤ ((G.size : ℝ) + 2) ^ Cs

/-- Cost of one guess of `tryGuesses` on a graph of size `N` with parameter
`k`: a step, a kernel call, a Wu–Wang call on a kernel with at most `4k`
vertices and size at most `(N + 2)^Cc`, and a lift. -/
noncomputable def guessCost (Cw Cc Cs N k : ℕ) : ℝ :=
  ((N : ℝ) + 2) ^ Cs + 2 * ((N : ℝ) + 2) ^ Cc +
    (((N : ℝ) + 2) ^ Cc + 2) ^ Cw * 2 ^ ((Cw : ℝ) * gWW (4 * (k : ℝ)))

/-- Cost of one round of `upTo`: a step and a compression with at most
`2^{k+1}` guesses. -/
noncomputable def roundCost (Cw Cc Cs N k : ℕ) : ℝ :=
  ((N : ℝ) + 2) ^ Cs + 2 ^ (k + 1) * guessCost Cw Cc Cs N k

-- proof of `guessCost_nonneg` by claude-haiku (fallback, compile round 1)
/-- `guessCost` is non-negative (all terms are). -/
theorem guessCost_nonneg (Cw Cc Cs N k : ℕ) : 0 ≤ guessCost Cw Cc Cs N k := by
  unfold guessCost
  positivity

-- proof of `roundCost_nonneg` by claude-haiku (fallback, compile round 1)
/-- `roundCost` is non-negative (all terms are). -/
theorem roundCost_nonneg (Cw Cc Cs N k : ℕ) : 0 ≤ roundCost Cw Cc Cs N k := by
  unfold roundCost
  have := guessCost_nonneg Cw Cc Cs N k
  positivity

-- proof of `roundCost_mono` by claude-haiku (fallback, compile round 1)
/-- `roundCost` is monotone in the size and in `k` (using `gWW_mono`). -/
theorem roundCost_mono (Cw Cc Cs : ℕ) {N N' k k' : ℕ} (hN : N ≤ N') (hk : k ≤ k') :
    roundCost Cw Cc Cs N k ≤ roundCost Cw Cc Cs N' k' := by
  have hN' : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN
  have hk' : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk
  have hN2 : (0:ℝ) ≤ (N:ℝ) + 2 := by positivity
  have hbase : (N:ℝ) + 2 ≤ (N':ℝ) + 2 := by linarith
  have hbaseC : ((N:ℝ)+2)^Cc ≤ ((N':ℝ)+2)^Cc := pow_le_pow_left₀ hN2 hbase Cc
  have hT1 : ((N:ℝ)+2)^Cs ≤ ((N':ℝ)+2)^Cs := pow_le_pow_left₀ hN2 hbase Cs
  have hbase2 : ((N:ℝ)+2)^Cc + 2 ≤ ((N':ℝ)+2)^Cc + 2 := by linarith
  have hg : gWW (4 * (k:ℝ)) ≤ gWW (4 * (k':ℝ)) :=
    gWW_mono (by positivity) (by linarith)
  have hexp : (Cw:ℝ) * gWW (4 * (k:ℝ)) ≤ (Cw:ℝ) * gWW (4 * (k':ℝ)) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have hpow2 : (2:ℝ) ^ ((Cw:ℝ) * gWW (4 * (k:ℝ))) ≤ (2:ℝ) ^ ((Cw:ℝ) * gWW (4 * (k':ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hwpow : (((N:ℝ)+2)^Cc + 2)^Cw ≤ (((N':ℝ)+2)^Cc + 2)^Cw :=
    pow_le_pow_left₀ (by positivity) hbase2 Cw
  have hT3 : (((N:ℝ)+2)^Cc + 2)^Cw * (2:ℝ) ^ ((Cw:ℝ) * gWW (4 * (k:ℝ)))
      ≤ (((N':ℝ)+2)^Cc + 2)^Cw * (2:ℝ) ^ ((Cw:ℝ) * gWW (4 * (k':ℝ))) :=
    mul_le_mul hwpow hpow2 (by positivity) (by positivity)
  have hguess : guessCost Cw Cc Cs N k ≤ guessCost Cw Cc Cs N' k' := by
    unfold guessCost
    linarith
  have hk2 : (2:ℝ)^(k+1) ≤ (2:ℝ)^(k'+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hG0 : 0 ≤ guessCost Cw Cc Cs N k := guessCost_nonneg Cw Cc Cs N k
  have h1 : (2:ℝ)^(k+1) * guessCost Cw Cc Cs N k ≤ (2:ℝ)^(k'+1) * guessCost Cw Cc Cs N' k' :=
    mul_le_mul hk2 hguess hG0 (by positivity)
  unfold roundCost
  linarith

/-! ## Cost of the programs -/

-- proof of `tryGuesses_time` by claude-haiku (fallback, compile round 1)
/-- Cost of `tryGuesses`: at most `guessCost` per guess. Induction on the
list; for each guess the precondition `CCLPre` holds (`cclPre_guess`), so the
kernel costs `≤ (N+2)^Cc`, the kernel has size `≤ (N+2)^Cc`, is simple with
`X' ⊆ U'` and `|U'| ≤ 4k' ≤ 4k` (`ccl_correct`), so Wu–Wang costs
`≤ ((N+2)^Cc + 2)^Cw · 2^{Cw g(4k)}` (`gWW_mono`), and the lift costs
`≤ (N+2)^Cc`. -/
theorem tryGuesses_time (M : Model FVSOps ℕ) (hM : Admissible M) {Cw Cc Cs : ℕ}
    (hc : CostConsts M Cw Cc Cs) {G : Graph} {U A0 : Finset (Fin G.n)} {k : ℕ}
    (hpre : CCLPre G U A0 k)
    (Ys : List (Finset (Fin G.n))) (hYs : ∀ Y ∈ Ys, Y ⊆ A0 ∧ Y.card ≤ k) :
    (((tryGuesses G U A0 k Ys).time M : ℕ) : ℝ) ≤ Ys.length * guessCost Cw Cc Cs G.size k := by
  classical
  revert hYs
  induction Ys with
  | nil =>
    intro _
    simp [tryGuesses]
  | cons Y Ys ih =>
    intro hYs
    obtain ⟨hYA, hYk⟩ := hYs Y (by simp)
    have ih' := ih (fun Z hZ => hYs Z (by simp [hZ]))
    have hpreY := cclPre_guess hpre hYA hYk
    obtain ⟨hKc, hKrest⟩ := hc.ccl G (U \ Y) (A0 \ Y) (k - Y.card) hpreY
    have hadm := hM.ccl_correct G (U \ Y) (A0 \ Y) (k - Y.card) hpreY
    have hstep := hc.step G
    have hC : (0:ℝ) ≤ ((G.size : ℝ) + 2) ^ Cc := by positivity
    have hS : (0:ℝ) ≤ ((G.size : ℝ) + 2) ^ Cs := by positivity
    have hW : (0:ℝ) ≤ (((G.size : ℝ) + 2) ^ Cc + 2) ^ Cw * 2 ^ ((Cw : ℝ) * gWW (4 * (k : ℝ))) := by
      positivity
    have hgc : guessCost Cw Cc Cs G.size k = ((G.size : ℝ) + 2) ^ Cs + 2 * ((G.size : ℝ) + 2) ^ Cc
        + (((G.size : ℝ) + 2) ^ Cc + 2) ^ Cw * 2 ^ ((Cw : ℝ) * gWW (4 * (k : ℝ))) := rfl
    have hLg : (0:ℝ) ≤ (Ys.length : ℝ) * guessCost Cw Cc Cs G.size k :=
      mul_nonneg (Nat.cast_nonneg _) (guessCost_nonneg _ _ _ _ _)
    have hL : ((Ys.length + 1 : ℕ) : ℝ) * guessCost Cw Cc Cs G.size k
        = (Ys.length : ℝ) * guessCost Cw Cc Cs G.size k + guessCost Cw Cc Cs G.size k := by
      push_cast; ring
    rw [List.length_cons, hL]
    rcases hK : M.evalQuery (FVSOps.kernel G (U \ Y) (A0 \ Y) (k - Y.card)) with _ | K
    · simp only [tryGuesses, Prog.time_bind, Prog.time_lift, Prog.eval_lift, hK, Prog.time_pure]
      push_cast
      linarith
    · obtain ⟨hk', hsimp, hXU, hcard4, -, -⟩ := hadm K hK
      have hsz := (hKrest K hK).1
      have hlift := (hKrest K hK).2
      have hcardN : K.U'.card ≤ 4 * k := by omega
      have hcardR : ((K.U'.card : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hcardN
      have hgg : gWW ((K.U'.card : ℕ) : ℝ) ≤ gWW (4 * (k : ℝ)) :=
        gWW_mono (by positivity) hcardR
      have hww := hc.ww K.G' K.U' K.X' hsimp hXU
      have h1 : ((K.G'.size : ℝ) + 2) ^ Cw ≤ (((G.size : ℝ) + 2) ^ Cc + 2) ^ Cw :=
        pow_le_pow_left₀ (by positivity) (by linarith) Cw
      have h2 : (2:ℝ) ^ ((Cw : ℝ) * gWW ((K.U'.card : ℕ) : ℝ))
          ≤ 2 ^ ((Cw : ℝ) * gWW (4 * (k : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hgg (by positivity))
      have hWW : ((M.cost (FVSOps.wuWang K.G' K.U' K.X') : ℕ) : ℝ)
          ≤ (((G.size : ℝ) + 2) ^ Cc + 2) ^ Cw * 2 ^ ((Cw : ℝ) * gWW (4 * (k : ℝ))) :=
        hww.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
      simp only [tryGuesses, Prog.time_bind, Prog.time_lift, Prog.eval_lift, hK, Prog.time_pure]
      rcases hr : M.evalQuery (FVSOps.wuWang K.G' K.U' K.X') with _ | S'
      · simp only [hr]
        push_cast
        linarith
      · simp only [hr]
        by_cases hs : S'.card ≤ K.k'
        · simp only [hs, ↓reduceIte, Prog.time_bind, Prog.time_lift, Prog.eval_lift, Prog.time_pure]
          push_cast
          have hl := hlift S'
          linarith
        · simp only [hs, ↓reduceIte]
          push_cast
          linarith

-- proof of `compress_time` by claude-haiku (fallback, compile round 1)
/-- Cost of `compress`: at most `2^{k+1}` guesses (subsets of `A₀`,
`|A₀| = k + 1`), each costing `≤ guessCost` (`tryGuesses_time`). -/
theorem compress_time (M : Model FVSOps ℕ) (hM : Admissible M) {Cw Cc Cs : ℕ}
    (hc : CostConsts M Cw Cc Cs) {G : Graph} {U A0 : Finset (Fin G.n)} {k : ℕ}
    (hpre : CCLPre G U A0 k) :
    (((compress G U A0 k).time M : ℕ) : ℝ) ≤ 2 ^ (k + 1) * guessCost Cw Cc Cs G.size k := by
  classical
  have hcardA : A0.card = k + 1 := by
    obtain ⟨-, -, h3, -⟩ := hpre
    exact h3
  have hlen : ((A0.powerset.filter (fun Y => Y.card ≤ k)).toList.length : ℝ) ≤ 2 ^ (k + 1) := by
    rw [Finset.length_toList]
    have h1 := Finset.card_filter_le A0.powerset (fun Y => Y.card ≤ k)
    rw [Finset.card_powerset, hcardA] at h1
    exact_mod_cast h1
  have ht := tryGuesses_time M hM hc hpre (A0.powerset.filter (fun Y => Y.card ≤ k)).toList (by
    intro Y hY
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hY
    exact ⟨hY.1, hY.2⟩)
  unfold compress
  refine ht.trans ?_
  exact mul_le_mul_of_nonneg_right hlen (guessCost_nonneg _ _ _ _ _)

-- proof of `upTo_time` by claude-haiku (fallback, compile round 2)
/-- Cost of `upTo`: at most `roundCost` per round. Induction on `i`; the
compression in round `i + 1` is only called when its precondition holds
(`upTo_correct`, `upTo_round`, `Graph.simpleOn_mono`), so `compress_time`
applies. -/
theorem upTo_time (M : Model FVSOps ℕ) (hM : Admissible M) {Cw Cc Cs : ℕ}
    (hc : CostConsts M Cw Cc Cs) {G : Graph} {U : Finset (Fin G.n)} (hU : G.SimpleOn U)
    (k i : ℕ) :
    (((upTo G U k i).time M : ℕ) : ℝ) ≤ i * roundCost Cw Cc Cs G.size k := by
  classical
  induction i with
  | zero => simp [upTo]
  | succ i ih =>
    have hstep := hc.step G
    have hrcdef : roundCost Cw Cc Cs G.size k
        = ((G.size : ℝ) + 2) ^ Cs + 2 ^ (k + 1) * guessCost Cw Cc Cs G.size k := rfl
    have hrc : ((G.size : ℝ) + 2) ^ Cs ≤ roundCost Cw Cc Cs G.size k := by
      have h2 : (0:ℝ) ≤ 2 ^ (k + 1) * guessCost Cw Cc Cs G.size k :=
        mul_nonneg (by positivity) (guessCost_nonneg _ _ _ _ _)
      linarith
    have hL : ((i + 1 : ℕ) : ℝ) * roundCost Cw Cc Cs G.size k
        = (i : ℝ) * roundCost Cw Cc Cs G.size k + roundCost Cw Cc Cs G.size k := by
      push_cast; ring
    rw [hL]
    simp only [upTo, Prog.time_bind, Prog.time_lift, Prog.eval_lift, Prog.time_pure]
    push_cast
    rcases hr : (upTo G U k i).eval M with _ | S
    · simp only [hr, Prog.time_pure]
      push_cast
      linarith
    · have hcorr : S.card ≤ k ∧ G.IsFVSOn (U.filter (fun v => v.val < i)) S := by
        have h := upTo_correct M hM hU k i
        rw [hr] at h
        exact h
      simp only [hr]
      by_cases hA : (S ∪ U.filter (fun v => v.val = i)).card ≤ k
      · simp only [hA, ↓reduceIte, Prog.time_pure]
        push_cast
        linarith
      · simp only [hA, ↓reduceIte]
        have hR := upTo_round hcorr.2 hcorr.1
        have hIF := hR.2
        unfold Graph.IsFVSOn at hIF
        have hpre2 : CCLPre G (U.filter (fun v => v.val < i + 1))
            (S ∪ U.filter (fun v => v.val = i)) k :=
          ⟨Graph.simpleOn_mono hU (Finset.filter_subset _ _), hIF.1, by omega, hIF.2⟩
        have hcomp := compress_time M hM hc hpre2
        push_cast
        linarith

-- proof of `fvs_time_le` by claude-haiku (fallback, compile round 1)
/-- Cost of `fvs`: a step on `G`, the iterative compression on
`H = subdivide G` restricted to `univ \ loopVerts G` (simple by
`subdivide_simpleOn`, so `upTo_time` applies) with `H.n` rounds, and a step on
`H`. In the branch `k < |loopVerts G|` only the first step is paid; the
other terms are non-negative (`roundCost_nonneg`). -/
theorem fvs_time_le (M : Model FVSOps ℕ) (hM : Admissible M) {Cw Cc Cs : ℕ}
    (hc : CostConsts M Cw Cc Cs) (G : Graph) (k : ℕ) :
    (((fvs G k).time M : ℕ) : ℝ) ≤
      ((G.size : ℝ) + 2) ^ Cs + (((subdivide G).size : ℝ) + 2) ^ Cs +
        ((subdivide G).n : ℝ) *
          roundCost Cw Cc Cs (subdivide G).size (k - (loopVerts G).card) := by
  classical
  have hstep := hc.step G
  have hstepH := hc.step (subdivide G)
  have hnn : (0:ℝ) ≤ ((subdivide G).n : ℝ) *
      roundCost Cw Cc Cs (subdivide G).size (k - (loopVerts G).card) :=
    mul_nonneg (Nat.cast_nonneg _) (roundCost_nonneg _ _ _ _ _)
  have hSH : (0:ℝ) ≤ (((subdivide G).size : ℝ) + 2) ^ Cs := by positivity
  by_cases hk : k < (loopVerts G).card
  · simp only [fvs, hk, ↓reduceIte, Prog.time_bind, Prog.time_lift, Prog.time_pure]
    push_cast
    linarith
  · have hT := upTo_time M hM hc (subdivide_simpleOn G) (k - (loopVerts G).card) (subdivide G).n
    simp only [fvs, hk, ↓reduceIte, Prog.time_bind, Prog.time_lift, Prog.time_pure]
    split
    all_goals
      simp only [Prog.time_pure, add_zero]
      push_cast
      linarith

-- proof of `subdivide_size_le` by claude-haiku (fallback, compile round 1)
/-- `|subdivide G| = (n + m) + 2m ≤ 3 (n + m)`. -/
theorem subdivide_size_le (G : Graph) : (subdivide G).size ≤ 3 * G.size := by
  unfold Graph.size subdivide
  simp only
  omega

-- proof of `subdivide_n_le` by claude-haiku (fallback, compile round 1)
/-- `subdivide G` has `n + m = |G|` vertices. -/
theorem subdivide_n_le (G : Graph) : (subdivide G).n ≤ G.size := by
  exact le_of_eq rfl

/-! ## The final bound -/

-- proof of `roundCost_le` by claude-haiku (fallback, compile round 1)
/-- One round on a graph of size `3N` costs at most
`2^k · 2^{C g(k)} · (N + 2)^C` for a constant `C` depending on `Cw, Cc, Cs`
only: `2^{k+1} = 2 · 2^k`, `2^{Cw g(4k)} ≤ 2^{16 Cw g(k)}`
(`gWW_four_mul_le`, `gWW_nonneg`), `3N + 2 ≤ (N + 2)^2`, and
`(N+2)^a + 2 ≤ (N+2)^{a+1}`; take e.g. `C ≥ 16 Cw` and large enough for the
polynomial part. -/
theorem roundCost_le (Cw Cc Cs : ℕ) :
    ∃ C : ℕ, ∀ N k : ℕ,
      roundCost Cw Cc Cs (3 * N) k ≤ 2 ^ k * 2 ^ (C * gWW k) * ((N : ℝ) + 2) ^ C := by
  classical
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M : ℕ, 2 * Cs ≤ M ∧ (2 * Cc + 2) * Cw ≤ M ∧ 2 * Cc + 2 ≤ M :=
    ⟨2 * Cs + (2 * Cc + 2) * Cw + 2 * Cc + 2, by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨16 * Cw + M + 4, fun N k => ?_⟩
  have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hP1 : (1:ℝ) ≤ (N:ℝ) + 2 := by linarith
  have hP2 : (2:ℝ) ≤ (N:ℝ) + 2 := by linarith
  have hy0 : (0:ℝ) ≤ 3 * (N:ℝ) + 2 := by linarith
  have hyP : 3 * (N:ℝ) + 2 ≤ ((N:ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg (N:ℝ)]
  have hcast : ((3 * N : ℕ) : ℝ) = 3 * (N:ℝ) := by push_cast; ring
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hg : (0:ℝ) ≤ gWW (k:ℝ) := gWW_nonneg hk0
  have hCw : (0:ℝ) ≤ (Cw:ℝ) := Nat.cast_nonneg _
  have hyc2 : (3 * (N:ℝ) + 2) ^ Cc ≤ ((N:ℝ) + 2) ^ (2 * Cc) := by
    calc (3 * (N:ℝ) + 2) ^ Cc ≤ (((N:ℝ) + 2) ^ 2) ^ Cc := pow_le_pow_left₀ hy0 hyP Cc
      _ = ((N:ℝ) + 2) ^ (2 * Cc) := by rw [← pow_mul]
  have hys : (3 * (N:ℝ) + 2) ^ Cs ≤ ((N:ℝ) + 2) ^ (2 * Cs) := by
    calc (3 * (N:ℝ) + 2) ^ Cs ≤ (((N:ℝ) + 2) ^ 2) ^ Cs := pow_le_pow_left₀ hy0 hyP Cs
      _ = ((N:ℝ) + 2) ^ (2 * Cs) := by rw [← pow_mul]
  have hA0 : (0:ℝ) ≤ ((N:ℝ) + 2) ^ M := by positivity
  have hfs : (3 * (N:ℝ) + 2) ^ Cs ≤ ((N:ℝ) + 2) ^ M :=
    hys.trans (pow_le_pow_right₀ hP1 hM1)
  have hfc : (3 * (N:ℝ) + 2) ^ Cc ≤ ((N:ℝ) + 2) ^ M :=
    hyc2.trans (pow_le_pow_right₀ hP1 (by omega))
  have hy3 : (3 * (N:ℝ) + 2) ^ Cc + 2 ≤ ((N:ℝ) + 2) ^ (2 * Cc + 2) := by
    have ha : (1:ℝ) ≤ ((N:ℝ) + 2) ^ (2 * Cc) := one_le_pow₀ hP1
    have hpow : ((N:ℝ) + 2) ^ (2 * Cc + 2) = ((N:ℝ) + 2) ^ (2 * Cc) * ((N:ℝ) + 2) ^ 2 :=
      pow_add _ _ _
    have h4 : (4:ℝ) ≤ ((N:ℝ) + 2) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ ((N:ℝ) + 2) ^ (2 * Cc))
    rw [hpow]
    linarith
  have hy4 : ((3 * (N:ℝ) + 2) ^ Cc + 2) ^ Cw ≤ ((N:ℝ) + 2) ^ M := by
    calc ((3 * (N:ℝ) + 2) ^ Cc + 2) ^ Cw ≤ (((N:ℝ) + 2) ^ (2 * Cc + 2)) ^ Cw :=
          pow_le_pow_left₀ (by positivity) hy3 Cw
      _ = ((N:ℝ) + 2) ^ ((2 * Cc + 2) * Cw) := by rw [← pow_mul]
      _ ≤ ((N:ℝ) + 2) ^ M := pow_le_pow_right₀ hP1 hM2
  have hR : (2:ℝ) ^ ((Cw:ℝ) * gWW (4 * (k:ℝ))) ≤ 2 ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left (gWW_four_mul_le hk0) hCw
    push_cast
    nlinarith
  have hLg1 : (1:ℝ) ≤ 2 ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hg)
  have hLg' : (2:ℝ) ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ))
      ≤ 2 ^ (((16 * Cw + M + 4 : ℕ) : ℝ) * gWW (k:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (M:ℝ) + 4) hg]
  have hPC : 9 * ((N:ℝ) + 2) ^ M ≤ ((N:ℝ) + 2) ^ (16 * Cw + M + 4) := by
    have h1 : ((N:ℝ) + 2) ^ (M + 4) ≤ ((N:ℝ) + 2) ^ (16 * Cw + M + 4) :=
      pow_le_pow_right₀ hP1 (by omega)
    have h2 : ((N:ℝ) + 2) ^ (M + 4) = ((N:ℝ) + 2) ^ M * ((N:ℝ) + 2) ^ 4 := pow_add _ _ _
    have h3 : (2:ℝ) ^ 4 ≤ ((N:ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hP2 4
    have h6 := mul_le_mul_of_nonneg_left h3 hA0
    nlinarith
  have hX : ((3 * (N:ℝ) + 2) ^ Cc + 2) ^ Cw * 2 ^ ((Cw:ℝ) * gWW (4 * (k:ℝ)))
      ≤ ((N:ℝ) + 2) ^ M * 2 ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ)) :=
    mul_le_mul hy4 hR (by positivity) hA0
  have hAL0 : (0:ℝ) ≤ ((N:ℝ) + 2) ^ M * 2 ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ)) := by
    positivity
  have hin : (3 * (N:ℝ) + 2) ^ Cs + 2 * (3 * (N:ℝ) + 2) ^ Cc
      + ((3 * (N:ℝ) + 2) ^ Cc + 2) ^ Cw * 2 ^ ((Cw:ℝ) * gWW (4 * (k:ℝ)))
      ≤ 4 * (((N:ℝ) + 2) ^ M * 2 ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ))) := by
    have hA_AL : ((N:ℝ) + 2) ^ M ≤ ((N:ℝ) + 2) ^ M * 2 ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ)) :=
      le_mul_of_one_le_right hA0 hLg1
    linarith
  have hpow2 : (2:ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hT0 : (0:ℝ) ≤ 2 ^ k := by positivity
  have hT1 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hin (by positivity : (0:ℝ) ≤ 2 * 2 ^ k)
  have hAL := le_mul_of_one_le_right hA0 hLg1
  have hTAL := le_mul_of_one_le_left hAL0 hT1
  have hfinal : (2 ^ k * 2 ^ (((16 * Cw : ℕ) : ℝ) * gWW (k:ℝ))) * (9 * ((N:ℝ) + 2) ^ M)
      ≤ (2 ^ k * 2 ^ (((16 * Cw + M + 4 : ℕ) : ℝ) * gWW (k:ℝ))) * ((N:ℝ) + 2) ^ (16 * Cw + M + 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hLg' hT0) hPC (by positivity) (by positivity)
  unfold roundCost guessCost
  rw [hcast, hpow2]
  linarith

-- proof of `final_cost_bound` by claude-haiku (fallback, compile round 1)
/-- The final cost bound: with `a ≤ 3N` (size of `subdivide G`), `b ≤ N`
(its number of vertices) and `k' ≤ k`, the bound of `fvs_time_le` is at most
`2^k · 2^{C g(k)} · (N + 2)^C` (`roundCost_mono`, `roundCost_le`, and
`2^k · 2^{C g(k)} ≥ 1`). -/
theorem final_cost_bound (Cw Cc Cs : ℕ) :
    ∃ C : ℕ, ∀ N a b k k' : ℕ, a ≤ 3 * N → b ≤ N → k' ≤ k →
      ((N : ℝ) + 2) ^ Cs + ((a : ℝ) + 2) ^ Cs + (b : ℝ) * roundCost Cw Cc Cs a k' ≤
        2 ^ k * 2 ^ (C * gWW k) * ((N : ℝ) + 2) ^ C := by
  classical
  obtain ⟨C, hC⟩ := roundCost_le Cw Cc Cs
  refine ⟨2 * Cs + C + 3, fun N a b k k' ha hb hk => ?_⟩
  have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hg : (0:ℝ) ≤ gWW (k:ℝ) := gWW_nonneg hk0
  have hP1 : (1:ℝ) ≤ (N:ℝ) + 2 := by linarith
  have hP2 : (2:ℝ) ≤ (N:ℝ) + 2 := by linarith
  have hPN : (N:ℝ) ≤ (N:ℝ) + 2 := by linarith
  have hab : (a:ℝ) + 2 ≤ ((N:ℝ) + 2) ^ 2 := by
    have ha' : (a:ℝ) ≤ 3 * (N:ℝ) := by exact_mod_cast ha
    nlinarith [sq_nonneg (N:ℝ)]
  have hrcm : roundCost Cw Cc Cs a k' ≤ roundCost Cw Cc Cs (3 * N) k :=
    roundCost_mono Cw Cc Cs ha hk
  have hrc0 : (0:ℝ) ≤ roundCost Cw Cc Cs a k' := roundCost_nonneg _ _ _ _ _
  have h1 : (b:ℝ) * roundCost Cw Cc Cs a k' ≤ (N:ℝ) * roundCost Cw Cc Cs (3 * N) k :=
    mul_le_mul (by exact_mod_cast hb) hrcm hrc0 hN
  have hX := hC N k
  have h2 : (N:ℝ) * roundCost Cw Cc Cs (3 * N) k
      ≤ (N:ℝ) * (2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ C) :=
    mul_le_mul_of_nonneg_left hX hN
  have hT0 : (0:ℝ) ≤ 2 ^ k := by positivity
  have hT1 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hL1 : (1:ℝ) ≤ 2 ^ (C * gWW k) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hg)
  have hLL : (2:ℝ) ^ (C * gWW k) ≤ 2 ^ (((2 * Cs + C + 3 : ℕ) : ℝ) * gWW k) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 * (Cs:ℝ) + 3) hg]
  have hPs : ((N:ℝ) + 2) ^ Cs ≤ ((N:ℝ) + 2) ^ (2 * Cs + C + 1) :=
    pow_le_pow_right₀ hP1 (by omega)
  have hPa : ((a:ℝ) + 2) ^ Cs ≤ ((N:ℝ) + 2) ^ (2 * Cs + C + 1) := by
    calc ((a:ℝ) + 2) ^ Cs ≤ (((N:ℝ) + 2) ^ 2) ^ Cs := pow_le_pow_left₀ (by positivity) hab Cs
      _ = ((N:ℝ) + 2) ^ (2 * Cs) := by rw [← pow_mul]
      _ ≤ ((N:ℝ) + 2) ^ (2 * Cs + C + 1) := pow_le_pow_right₀ hP1 (by omega)
  have hPC : ((N:ℝ) + 2) ^ (C + 1) ≤ ((N:ℝ) + 2) ^ (2 * Cs + C + 1) :=
    pow_le_pow_right₀ hP1 (by omega)
  have hQ0 : (0:ℝ) ≤ ((N:ℝ) + 2) ^ (2 * Cs + C + 1) := by positivity
  have hX0 : (0:ℝ) ≤ 2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ C := by positivity
  have h3 : ((N:ℝ) + 2) * (2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ C)
      = 2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ (C + 1) := by ring
  have h4 : (N:ℝ) * (2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ C)
      ≤ ((N:ℝ) + 2) * (2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ C) :=
    mul_le_mul_of_nonneg_right hPN hX0
  have h5 : 2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ (C + 1)
      ≤ 2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ (2 * Cs + C + 1) :=
    mul_le_mul_of_nonneg_left hPC (by positivity)
  have hTL : (1:ℝ) ≤ 2 ^ k * 2 ^ (C * gWW k) := one_le_mul_of_one_le_of_one_le hT1 hL1
  have hTLQ : ((N:ℝ) + 2) ^ (2 * Cs + C + 1)
      ≤ 2 ^ k * 2 ^ (C * gWW k) * ((N:ℝ) + 2) ^ (2 * Cs + C + 1) :=
    le_mul_of_one_le_left hQ0 hTL
  have hP4 : (4:ℝ) ≤ ((N:ℝ) + 2) ^ 2 := by nlinarith
  have hq : 3 * ((N:ℝ) + 2) ^ (2 * Cs + C + 1) ≤ ((N:ℝ) + 2) ^ (2 * Cs + C + 1) * ((N:ℝ) + 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hP4 hQ0]
  have hPD2 : ((N:ℝ) + 2) ^ (2 * Cs + C + 3)
      = ((N:ℝ) + 2) ^ (2 * Cs + C + 1) * ((N:ℝ) + 2) ^ 2 := by ring
  have hfin1 : 2 ^ k * 2 ^ (C * gWW k) * (3 * ((N:ℝ) + 2) ^ (2 * Cs + C + 1))
      ≤ 2 ^ k * 2 ^ (((2 * Cs + C + 3 : ℕ) : ℝ) * gWW k) * ((N:ℝ) + 2) ^ (2 * Cs + C + 3) := by
    rw [hPD2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hLL hT0) hq (by positivity) (by positivity)
  linarith

end SubexpDeletion
