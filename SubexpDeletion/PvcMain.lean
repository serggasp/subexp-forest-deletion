module

public import SubexpDeletion.PvcEncode
public import SubexpDeletion.Cost

@[expose] public section

/-!
# Helper lemmas for `pvcAdmissible_exists` and `pvc_correct_and_time`

* A model answering by classical choice at cost 0 is admissible
  (`trivModel_admissible`); its kernel returns the empty graph with `k' = 0`
  on yes-instances.
* `pvc` makes the queries `step G`, `kernel G k` and, if a kernel `K` is
  returned, `step K.G'` and `count` on `pvcCNF K.G'` with the form
  `Σ_v x_v` (`pvc_eval_*`, `pvc_time_*`).
* `satExp` is non-negative and monotone on `[0, ∞)`, `satExp (4x) ≤ 8 satExp x`,
  hence `satExp y ≤ c satExp x + d` for `y ≤ A x + A` (`satExp_affine_le`).
  The monotonicity of `x / √(log (x+16))` and `log log (4x+16) ≤ 2 log log (x+16)`
  are reused from `Cost.lean` (`div_sqrt_log_mono`, `loglog_four_mul_le`).
* The counting call on a kernel with `n' ≤ 5k` vertices costs at most
  `2^{C satExp k} (|I| + 2)^C` (`sat_term_le`).
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-! ## A trivial admissible model -/

/-- The graph with no vertices and no edges. -/
def emptyGraph : Graph := ⟨0, 0, Fin.elim0⟩

open Classical in
/-- The model answering every query correctly by classical choice, at cost 0;
its kernel is the empty graph with parameter 0 on yes-instances. -/
noncomputable def trivModel : Model PVCOps ℕ where
  evalQuery := fun q => match q with
    | .kernel G k => if G.PVCYes k then some ⟨emptyGraph, 0⟩ else none
    | .count N φ forms => numV N ⟨φ, []⟩ forms
    | .step _ => ()
  cost := fun _ => 0

/-- The empty graph is a yes-instance for `k = 0`: take `S = ∅`; there are no
vertices (`Fin 0` is empty, `Fin.elim0`). -/
theorem emptyGraph_yes : emptyGraph.PVCYes 0 := by
  exact ⟨∅, by simp, fun u => u.elim0⟩

/-- The empty graph has size 0: `rfl`. -/
theorem emptyGraph_size : emptyGraph.size = 0 := by
  rfl

open Classical in
/-- The kernel answer of `trivModel`: `rfl`. -/
theorem trivModel_kernel (G : Graph) (k : ℕ) :
    trivModel.evalQuery (PVCOps.kernel G k) =
      if G.PVCYes k then some ⟨emptyGraph, 0⟩ else none := by
  rfl

-- proof of `trivModel_admissible` by claude-haiku (fallback, compile round 2)
/-- `trivModel` is admissible: kernel fields by `trivModel_kernel` and
`split_ifs` (`emptyGraph_yes`, `emptyGraph_size`), `count_correct` by
`rfl`, all cost fields with `C = 0` since every cost is 0
(`positivity` for the right-hand sides). -/
theorem trivModel_admissible : PVCAdmissible trivModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G k h hy
    simp [trivModel_kernel, hy] at h
  · intro G k K h
    rw [trivModel_kernel] at h
    split_ifs at h with hy
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_le _, by simp [emptyGraph], ⟨fun _ => emptyGraph_yes, fun _ => hy⟩⟩
  · refine ⟨0, fun G k => ⟨?_, fun K h => ?_⟩⟩
    · simp [trivModel]
    · rw [trivModel_kernel] at h
      split_ifs at h with hy
      · simp only [Option.some.injEq] at h
        subst h
        simp [emptyGraph_size]
  · intro N φ forms _ _
    rfl
  · intro b
    refine ⟨0, fun N φ forms W _ _ _ _ => ?_⟩
    simp [trivModel]
  · refine ⟨0, fun G => ?_⟩
    simp [trivModel]

/-! ## Evaluation and cost of `pvc` -/

/-- `pvc` answers `false` if the kernel says NO: `simp [pvc, h]`. -/
theorem pvc_eval_none (M : Model PVCOps ℕ) (G : Graph) (k : ℕ)
    (h : M.evalQuery (PVCOps.kernel G k) = none) : (pvc G k).eval M = false := by
  simp [pvc, h]

/-- `pvc` tests the numbers `N_j`, `j ≤ k'`, of the kernel's formula:
`simp [pvc, h]`. -/
theorem pvc_eval_some (M : Model PVCOps ℕ) (G : Graph) (k : ℕ) (K : PKernel)
    (h : M.evalQuery (PVCOps.kernel G k) = some K) :
    (pvc G k).eval M = decide (∃ j ≤ K.k',
      0 < M.evalQuery (PVCOps.count K.G'.n (pvcCNF K.G') [sizeForm K.G'.n]) [j]) := by
  simp [pvc, h]

/-- Cost of `pvc` if the kernel says NO: `simp [pvc, Prog.time_bind, h]`. -/
theorem pvc_time_none (M : Model PVCOps ℕ) (G : Graph) (k : ℕ)
    (h : M.evalQuery (PVCOps.kernel G k) = none) :
    (pvc G k).time M = M.cost (PVCOps.step G) + M.cost (PVCOps.kernel G k) := by
  simp [pvc, h]

/-- Cost of `pvc` with a kernel: `simp [pvc, Prog.time_bind, h]`, `add_assoc`. -/
theorem pvc_time_some (M : Model PVCOps ℕ) (G : Graph) (k : ℕ) (K : PKernel)
    (h : M.evalQuery (PVCOps.kernel G k) = some K) :
    (pvc G k).time M = M.cost (PVCOps.step G) + M.cost (PVCOps.kernel G k) +
      M.cost (PVCOps.step K.G') +
        M.cost (PVCOps.count K.G'.n (pvcCNF K.G') [sizeForm K.G'.n]) := by
  simp [pvc, h, add_assoc]

/-- A vertex set of size at most `k'` covering every 3-path exists iff some
`N_j`, `j ≤ k'`, is positive (`Proved.pvcCNF_count`). -/
theorem pvcYes_iff_count (G : Graph) (k : ℕ) :
    (∃ j ≤ k, 0 < numV G.n ⟨pvcCNF G, []⟩ [sizeForm G.n] [j]) ↔ G.PVCYes k := by
  classical
  simp only [Proved.pvcCNF_count, Finset.card_pos]
  constructor
  · rintro ⟨j, hj, S, hS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S, hS.1 ▸ hj, hS.2⟩
  · rintro ⟨S, hS, hc⟩
    exact ⟨S.card, hS, S, by simp [hc]⟩

/-- Correctness of `pvc`: if the kernel says NO, `pvc_eval_none` and
`kernel_no`; otherwise `pvc_eval_some`, `count_correct` (applicable by
`Proved.pvcCNF_wellformed`), `pvcYes_iff_count` and `kernel_some`. -/
theorem pvc_correct (M : Model PVCOps ℕ) (hM : PVCAdmissible M) (G : Graph) (k : ℕ) :
    (pvc G k).eval M = true ↔ G.PVCYes k := by
  rcases hK : M.evalQuery (PVCOps.kernel G k) with _ | K
  · rw [pvc_eval_none M G k hK]
    simp only [Bool.false_eq_true, false_iff]
    exact hM.kernel_no G k hK
  · have hc := hM.count_correct K.G'.n (pvcCNF K.G') [sizeForm K.G'.n]
      (Proved.pvcCNF_wellformed K.G').1 (Proved.pvcCNF_wellformed K.G').2.1
    rw [pvc_eval_some M G k K hK, hc, decide_eq_true_iff]
    exact (pvcYes_iff_count K.G' K.k').trans (hM.kernel_some G k K hK).2.2.symm

/-! ## Real-analysis facts about `satExp` -/

-- proof of `one_le_log_add16` by claude-haiku (fallback, compile round 1)
/-- `log (x + 16) ≥ 1` for `x ≥ 0`: `Real.le_log_iff_exp_le`,
`Real.exp_one_lt_d9` (as in `Cost.lean`). -/
theorem one_le_log_add16 {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (x + 16) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

-- proof of `satExp_nonneg` by claude-haiku (fallback, compile round 1)
/-- `satExp x ≥ 0` for `x ≥ 0`: numerator `x · log log (x+16) ≥ 0` by
`one_le_log_add16` and `Real.log_nonneg`, denominator `√· ≥ 0`. -/
theorem satExp_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ satExp x := by
  unfold satExp
  exact div_nonneg (mul_nonneg hx (Real.log_nonneg (one_le_log_add16 hx))) (Real.sqrt_nonneg _)

-- proof of `loglog_add16_mono` by claude-haiku (fallback, compile round 1)
/-- `log log (x + 16)` is non-negative and monotone on `[0, ∞)`:
`one_le_log_add16`, `Real.log_nonneg`, `Real.log_le_log` twice. -/
theorem loglog_add16_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ Real.log (Real.log (x + 16)) ∧
      Real.log (Real.log (x + 16)) ≤ Real.log (Real.log (y + 16)) := by
  have h1 := one_le_log_add16 hx
  have h2 : 1 ≤ Real.log (y + 16) := one_le_log_add16 (le_trans hx hxy)
  have hlog : Real.log (x + 16) ≤ Real.log (y + 16) :=
    Real.log_le_log (by linarith) (by linarith)
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) hlog⟩

-- proof of `satExp_mono` by claude-haiku (fallback, compile round 1)
/-- `satExp` is monotone on `[0, ∞)`: it is the product of the non-negative
monotone functions `x / √(log (x+16))` (`div_sqrt_log_mono`) and
`log log (x+16)` (`loglog_add16_mono`); compare `gWW_mono`. -/
theorem satExp_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : satExp x ≤ satExp y := by
  have hA := div_sqrt_log_mono hx hxy
  have hL := loglog_add16_mono hx hxy
  have hA0 : 0 ≤ x / Real.sqrt (Real.log (x + 16)) := div_nonneg hx (Real.sqrt_nonneg _)
  have e1 : satExp x = (x / Real.sqrt (Real.log (x + 16))) * Real.log (Real.log (x + 16)) := by
    unfold satExp; ring
  have e2 : satExp y = (y / Real.sqrt (Real.log (y + 16))) * Real.log (Real.log (y + 16)) := by
    unfold satExp; ring
  rw [e1, e2]
  exact mul_le_mul hA hL.2 hL.1 (le_trans hA0 hA)

-- proof of `satExp_four_mul_le` by claude-haiku (fallback, compile round 1)
/-- `satExp (4x) ≤ 8 satExp x` for `x ≥ 0`: factor 4 from `x`, factor 2 from
`loglog_four_mul_le`, and `√(log (4x+16)) ≥ √(log (x+16))`; compare
`gWW_four_mul_le`. -/
theorem satExp_four_mul_le {x : ℝ} (hx : 0 ≤ x) : satExp (4 * x) ≤ 8 * satExp x := by
  have hL := loglog_four_mul_le hx
  have h1 : 1 ≤ Real.log (x + 16) := one_le_log_add16 hx
  have h4 : 1 ≤ Real.log (4 * x + 16) := one_le_log_add16 (by linarith)
  have hm : Real.log (x + 16) ≤ Real.log (4 * x + 16) :=
    Real.log_le_log (by linarith) (by linarith)
  have hs : Real.sqrt (Real.log (x + 16)) ≤ Real.sqrt (Real.log (4 * x + 16)) :=
    Real.sqrt_le_sqrt hm
  have hspos : 0 < Real.sqrt (Real.log (x + 16)) := Real.sqrt_pos.mpr (by linarith)
  have hs4pos : 0 < Real.sqrt (Real.log (4 * x + 16)) := lt_of_lt_of_le hspos hs
  have hnum : 0 ≤ 4 * x := by linarith
  have hLnn : 0 ≤ 2 * Real.log (Real.log (x + 16)) := by
    have := Real.log_nonneg h1
    linarith
  unfold satExp
  calc 4 * x * Real.log (Real.log (4 * x + 16)) / Real.sqrt (Real.log (4 * x + 16))
      ≤ 4 * x * (2 * Real.log (Real.log (x + 16))) / Real.sqrt (Real.log (4 * x + 16)) := by
        apply div_le_div_of_nonneg_right _ hs4pos.le
        exact mul_le_mul_of_nonneg_left hL hnum
    _ ≤ 4 * x * (2 * Real.log (Real.log (x + 16))) / Real.sqrt (Real.log (x + 16)) := by
        apply div_le_div_of_nonneg_left _ hspos hs
        exact mul_nonneg hnum hLnn
    _ = 8 * (x * Real.log (Real.log (x + 16)) / Real.sqrt (Real.log (x + 16))) := by ring

-- proof of `satExp_pow_four_mul_le` by claude-haiku (fallback, compile round 1)
/-- Iterating: `satExp (4^j x) ≤ 8^j satExp x` (induction on `j`,
`satExp_four_mul_le` at `4^j x ≥ 0`, `pow_succ`). -/
theorem satExp_pow_four_mul_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    satExp (4 ^ j * x) ≤ 8 ^ j * satExp x := by
  induction j with
  | zero => simp
  | succ n ih =>
    have h4 : 0 ≤ (4:ℝ) ^ n * x := mul_nonneg (by positivity) hx
    calc satExp (4 ^ (n + 1) * x) = satExp (4 * (4 ^ n * x)) := by
          congr 1
          ring
      _ ≤ 8 * satExp (4 ^ n * x) := satExp_four_mul_le h4
      _ ≤ 8 * (8 ^ n * satExp x) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 8 ^ (n + 1) * satExp x := by ring

-- proof of `two_mul_le_four_pow` by claude-haiku (fallback, compile round 1)
/-- `2A ≤ 4^A` for naturals (`Nat.lt_two_pow` / induction), cast to `ℝ`. -/
theorem two_mul_le_four_pow (A : ℕ) : (2 * A : ℝ) ≤ 4 ^ A := by
  induction A with
  | zero => simp
  | succ n ih =>
    have h1 : (1:ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

-- proof of `satExp_affine_le` by claude-haiku (fallback, compile round 1)
/-- Affine arguments: for `y ≤ A x + A`, `satExp y ≤ 8^A satExp x + ⌈satExp (2A)⌉`.
If `x ≤ 1` then `y ≤ 2A` and `satExp_mono`, `Nat.le_ceil`, `satExp_nonneg`;
if `x ≥ 1` then `y ≤ 2A x ≤ 4^A x` (`two_mul_le_four_pow`), `satExp_mono` and
`satExp_pow_four_mul_le`. -/
theorem satExp_affine_le (A : ℕ) : ∃ c d : ℕ, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    y ≤ A * x + A → satExp y ≤ c * satExp x + d := by
  refine ⟨8 ^ A, ⌈satExp (2 * (A:ℝ))⌉₊, fun x y hx hy hxy => ?_⟩
  push_cast
  have hAn : (0:ℝ) ≤ A := Nat.cast_nonneg A
  have hd : satExp (2 * (A:ℝ)) ≤ (⌈satExp (2 * (A:ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  have hd0 : (0:ℝ) ≤ (⌈satExp (2 * (A:ℝ))⌉₊ : ℝ) := Nat.cast_nonneg _
  have hc : (0:ℝ) ≤ 8 ^ A * satExp x := mul_nonneg (by positivity) (satExp_nonneg hx)
  rcases le_total x 1 with h | h
  · have hAx : (A:ℝ) * x ≤ A := by nlinarith
    have hy2 : y ≤ 2 * (A:ℝ) := by linarith
    have hm := satExp_mono hy hy2
    linarith
  · have hAx : (A:ℝ) ≤ A * x := by nlinarith
    have hy2 : y ≤ 2 * (A:ℝ) * x := by nlinarith
    have h4 : 2 * (A:ℝ) * x ≤ 4 ^ A * x :=
      mul_le_mul_of_nonneg_right (two_mul_le_four_pow A) hx
    have hm := satExp_mono hy (le_trans hy2 h4)
    have hp := satExp_pow_four_mul_le A hx
    linarith

/-! ## Polynomial and exponential bookkeeping -/

-- proof of `nat_le_pow_add_two` by claude-haiku (fallback, compile round 1)
/-- `c ≤ (S + 2)^c`: `c < 2^c` (`Nat.lt_two_pow_self`) and
`2^c ≤ (S+2)^c` (`pow_le_pow_left₀`). -/
theorem nat_le_pow_add_two (S c : ℕ) : (c : ℝ) ≤ ((S : ℝ) + 2) ^ c := by
  have h1 : (c : ℝ) < 2 ^ c := by exact_mod_cast Nat.lt_two_pow_self
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have h2 : (2:ℝ) ^ c ≤ ((S : ℝ) + 2) ^ c :=
    pow_le_pow_left₀ (by norm_num) (by linarith) c
  linarith

-- proof of `add_two_le_pow_succ` by claude-haiku (fallback, compile round 1)
/-- `T ≤ (S+2)^a` implies `T + 2 ≤ (S+2)^(a+2)`: with `P = (S+2)^a ≥ 1`
(`one_le_pow₀`), `T + 2 ≤ P + 2 ≤ 4P ≤ (S+2)^2 P` (`pow_add`). -/
theorem add_two_le_pow_succ {S T : ℕ} {a : ℕ} (h : (T : ℝ) ≤ ((S : ℝ) + 2) ^ a) :
    (T : ℝ) + 2 ≤ ((S : ℝ) + 2) ^ (a + 2) := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hQ : (2:ℝ) ≤ (S : ℝ) + 2 := by linarith
  have hP : (1:ℝ) ≤ ((S : ℝ) + 2) ^ a := one_le_pow₀ (by linarith)
  have h4 : (4:ℝ) ≤ ((S : ℝ) + 2) ^ 2 := by nlinarith
  have key : 4 * ((S : ℝ) + 2) ^ a ≤ ((S : ℝ) + 2) ^ 2 * ((S : ℝ) + 2) ^ a :=
    mul_le_mul_of_nonneg_right h4 (by linarith)
  rw [pow_add, mul_comm]
  linarith

-- proof of `pow_compose_le` by claude-haiku (fallback, compile round 1)
/-- A polynomial in a polynomial: `(T + 2)^b ≤ (S + 2)^(b (a+2))`
(`add_two_le_pow_succ`, `pow_le_pow_left₀`, `pow_mul`). -/
theorem pow_compose_le {S T : ℕ} {a : ℕ} (h : (T : ℝ) ≤ ((S : ℝ) + 2) ^ a) (b : ℕ) :
    ((T : ℝ) + 2) ^ b ≤ ((S : ℝ) + 2) ^ (b * (a + 2)) := by
  have h1 := add_two_le_pow_succ h
  calc ((T : ℝ) + 2) ^ b ≤ (((S : ℝ) + 2) ^ (a + 2)) ^ b :=
        pow_le_pow_left₀ (by positivity) h1 b
    _ = ((S : ℝ) + 2) ^ (b * (a + 2)) := by rw [← pow_mul, mul_comm (a + 2) b]

-- proof of `sat_input_le_nat` by claude-haiku (fallback, compile round 1)
/-- Natural-number bound on the SAT input size:
`N + L + 2 ≤ (Cv + Cc + 2)(T + 2)^3` from `N ≤ Cv n' + Cv`,
`L ≤ Cc (n'+1)^3`, `n' ≤ T` (`nlinarith` with `T + 2 ≤ (T+2)^3`). -/
theorem sat_input_le_nat {Cv Cc n' T N L : ℕ} (hn : n' ≤ T) (hN : N ≤ Cv * n' + Cv)
    (hL : L ≤ Cc * (n' + 1) ^ 3) : N + L + 2 ≤ (Cv + Cc + 2) * (T + 2) ^ 3 := by
  have hP : T + 2 ≤ (T + 2) ^ 3 := Nat.le_self_pow (by norm_num) (T + 2)
  have h2 : (n' + 1) ^ 3 ≤ (T + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hNP : N ≤ Cv * (T + 2) ^ 3 := by
    calc N ≤ Cv * n' + Cv := hN
      _ = Cv * (n' + 1) := by ring
      _ ≤ Cv * (T + 2) := Nat.mul_le_mul_left Cv (by omega)
      _ ≤ Cv * (T + 2) ^ 3 := Nat.mul_le_mul_left Cv hP
  have hLP : L ≤ Cc * (T + 2) ^ 3 := le_trans hL (Nat.mul_le_mul_left Cc h2)
  have h1P : 0 < (T + 2) ^ 3 := by positivity
  have hexp : (Cv + Cc + 2) * (T + 2) ^ 3 = Cv * (T + 2) ^ 3 + Cc * (T + 2) ^ 3 + 2 * (T + 2) ^ 3 := by
    ring
  rw [hexp]
  omega

-- proof of `sat_input_le` by claude-haiku (fallback, compile round 3)
/-- The SAT input size is polynomial in `|I|`. With `Q = S + 2 ≥ 2` and
`P = Q^Ck ≥ 1` (`one_le_pow₀`): `n' ≤ T ≤ P`, so `n' + 1 ≤ 2P` and
`N + L + 2 ≤ 2 Cv P + 8 Cc P^3 + 2 ≤ (2 Cv + 8 Cc + 2) P^3`; on the other side
`Q^(Cv+Cc+2+3(Ck+1)) = Q^(Cv+Cc+2) · Q^3 · P^3 ≥ 2^(Cv+Cc+2) · 8 · P^3`
(`pow_add`, `pow_mul`, `pow_le_pow_left₀`) and
`2 Cv + 8 Cc + 2 ≤ 32 · 2^Cv · 2^Cc` (`Nat.lt_two_pow_self`).
(Do not go through `(T+2)^3 ≤ Q^(3(Ck+1))`: that is false for `T = 1, S = Ck = 0`.) -/
theorem sat_input_le {S T n' N L Cv Cc Ck : ℕ} (hn : n' ≤ T) (hN : N ≤ Cv * n' + Cv)
    (hL : L ≤ Cc * (n' + 1) ^ 3) (hT : (T : ℝ) ≤ ((S : ℝ) + 2) ^ Ck) :
    (N : ℝ) + L + 2 ≤ ((S : ℝ) + 2) ^ (Cv + Cc + 2 + 3 * (Ck + 1)) := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hCv : (0:ℝ) ≤ Cv := Nat.cast_nonneg Cv
  have hCc : (0:ℝ) ≤ Cc := Nat.cast_nonneg Cc
  have hQ2 : (2:ℝ) ≤ (S : ℝ) + 2 := by linarith
  have hR : ((S : ℝ) + 2) ^ (Cv + Cc + 2 + 3 * (Ck + 1))
      = ((S : ℝ) + 2) ^ (Cv + Cc + 2) * ((S : ℝ) + 2) ^ 3 * (((S : ℝ) + 2) ^ Ck) ^ 3 := by
    ring
  rw [hR]
  have hP1 : (1:ℝ) ≤ ((S : ℝ) + 2) ^ Ck := one_le_pow₀ (by linarith)
  have hP3 : (1:ℝ) ≤ (((S : ℝ) + 2) ^ Ck) ^ 3 := one_le_pow₀ hP1
  have hPP3 : ((S : ℝ) + 2) ^ Ck ≤ (((S : ℝ) + 2) ^ Ck) ^ 3 := by
    have hP2 : (1:ℝ) ≤ (((S : ℝ) + 2) ^ Ck) ^ 2 := one_le_pow₀ hP1
    have h := mul_le_mul_of_nonneg_left hP2 (by linarith : (0:ℝ) ≤ ((S : ℝ) + 2) ^ Ck)
    have e : ((S : ℝ) + 2) ^ Ck * (((S : ℝ) + 2) ^ Ck) ^ 2 = (((S : ℝ) + 2) ^ Ck) ^ 3 := by ring
    linarith
  have hn' : (n' : ℝ) ≤ ((S : ℝ) + 2) ^ Ck := le_trans (by exact_mod_cast hn) hT
  have hN' : (N : ℝ) ≤ Cv * ((n' : ℝ) + 1) := by
    have h := (by exact_mod_cast hN : (N : ℝ) ≤ Cv * n' + Cv)
    nlinarith
  have hL' : (L : ℝ) ≤ Cc * ((n' : ℝ) + 1) ^ 3 := by exact_mod_cast hL
  have hn1 : (n' : ℝ) + 1 ≤ 2 * ((S : ℝ) + 2) ^ Ck := by linarith
  have hcube : ((n' : ℝ) + 1) ^ 3 ≤ 8 * (((S : ℝ) + 2) ^ Ck) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) hn1 3
    have h8 : (2 * ((S : ℝ) + 2) ^ Ck) ^ 3 = 8 * (((S : ℝ) + 2) ^ Ck) ^ 3 := by ring
    linarith
  have hA : (N : ℝ) ≤ 2 * Cv * (((S : ℝ) + 2) ^ Ck) ^ 3 := by
    have h1 : (Cv : ℝ) * ((n' : ℝ) + 1) ≤ Cv * (2 * ((S : ℝ) + 2) ^ Ck) :=
      mul_le_mul_of_nonneg_left hn1 hCv
    have h2 : (2 * Cv : ℝ) * ((S : ℝ) + 2) ^ Ck ≤ 2 * Cv * (((S : ℝ) + 2) ^ Ck) ^ 3 :=
      mul_le_mul_of_nonneg_left hPP3 (by positivity)
    nlinarith
  have hB : (L : ℝ) ≤ 8 * Cc * (((S : ℝ) + 2) ^ Ck) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hcube hCc
    nlinarith
  have hK : (2 * Cv + 8 * Cc + 2 : ℝ) ≤ ((S : ℝ) + 2) ^ (Cv + Cc + 2) * ((S : ℝ) + 2) ^ 3 := by
    have hnat : Cv + Cc + 2 + 1 ≤ 2 ^ (Cv + Cc + 2) :=
      Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hlt : ((Cv + Cc + 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Cv + Cc + 2) := by
      exact_mod_cast hnat
    push_cast at hlt
    have h2 : (2 : ℝ) ^ (Cv + Cc + 2) ≤ ((S : ℝ) + 2) ^ (Cv + Cc + 2) :=
      pow_le_pow_left₀ (by norm_num) hQ2 _
    have hM : (Cv : ℝ) + Cc + 3 ≤ ((S : ℝ) + 2) ^ (Cv + Cc + 2) := by linarith
    have hQ8 : (8 : ℝ) ≤ ((S : ℝ) + 2) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hQ2 3
      norm_num at h
      linarith
    have hRnn : (0:ℝ) ≤ ((S : ℝ) + 2) ^ (Cv + Cc + 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hQ8 hRnn
    nlinarith
  have hfin : (N : ℝ) + L + 2 ≤ (2 * Cv + 8 * Cc + 2) * (((S : ℝ) + 2) ^ Ck) ^ 3 := by
    nlinarith
  exact hfin.trans (mul_le_mul_of_nonneg_right hK (by positivity))

-- proof of `two_rpow_le_pow` by claude-haiku (fallback, compile round 1)
/-- `2^(C d) ≤ (S+2)^(C d)` for the real power `2 ^ ((C:ℝ) * d)`:
`Real.rpow_natCast` after `Nat.cast_mul`, then `pow_le_pow_left₀`. -/
theorem two_rpow_le_pow (S C d : ℕ) :
    (2 : ℝ) ^ ((C : ℝ) * (d : ℝ)) ≤ ((S : ℝ) + 2) ^ (C * d) := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  rw [show (C : ℝ) * (d : ℝ) = ((C * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _

-- proof of `two_rpow_satExp_le` by claude-haiku (fallback, compile round 1)
/-- The exponential factor of the SAT call: from `satExp N ≤ c satExp k + d`,
`2^(C satExp N) ≤ 2^((C c) satExp k) · 2^(C d)`
(`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_add`). -/
theorem two_rpow_satExp_le {C c d N k : ℕ}
    (h : satExp N ≤ c * satExp k + d) :
    (2 : ℝ) ^ ((C : ℝ) * satExp N) ≤
      2 ^ (((C * c : ℕ) : ℝ) * satExp k) * 2 ^ ((C : ℝ) * (d : ℝ)) := by
  have hC : (0:ℝ) ≤ C := Nat.cast_nonneg C
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h hC
  push_cast
  nlinarith [h2]

-- proof of `sat_term_le` by claude-haiku (fallback, compile round 2)
/-- Cost of the SAT call on a kernel with `n' ≤ 5k` vertices and size `T ≤ (S+2)^Ck`:
`satExp_affine_le` with `A = 6 Cv` (as `N ≤ 5 Cv k + Cv`),
`two_rpow_satExp_le`, `two_rpow_le_pow`, `sat_input_le`, `pow_le_pow_left₀`;
take `C = Csat c + Csat (Cv + Cc + 2 + 3(Ck+1)) + Csat d`. -/
theorem sat_term_le (Csat Cv Cc Ck : ℕ) : ∃ C : ℕ, ∀ S T n' k N L : ℕ,
    n' ≤ T → n' ≤ 5 * k → N ≤ Cv * n' + Cv → L ≤ Cc * (n' + 1) ^ 3 →
    (T : ℝ) ≤ ((S : ℝ) + 2) ^ Ck →
    ((N : ℝ) + L + 2) ^ Csat * 2 ^ (Csat * satExp N) ≤ 2 ^ (C * satExp k) * ((S : ℝ) + 2) ^ C := by
  obtain ⟨c, d, hc⟩ := satExp_affine_le (6 * Cv)
  refine ⟨Csat * c + (Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d, ?_⟩
  intro S T n' k N L hn hn5 hN hL hT
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hCv : (0:ℝ) ≤ Cv := Nat.cast_nonneg Cv
  have hQ1 : (1:ℝ) ≤ (S : ℝ) + 2 := by linarith
  have hX : (0:ℝ) ≤ satExp (k : ℝ) := satExp_nonneg (Nat.cast_nonneg k)
  have hNreal : (N : ℝ) ≤ Cv * (n' : ℝ) + Cv := by exact_mod_cast hN
  have hn5r : (n' : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hn5
  have hN_le : (N : ℝ) ≤ ((6 * Cv : ℕ) : ℝ) * (k : ℝ) + ((6 * Cv : ℕ) : ℝ) := by
    push_cast
    have h1 : (Cv : ℝ) * (n' : ℝ) ≤ Cv * (5 * (k : ℝ)) := mul_le_mul_of_nonneg_left hn5r hCv
    linarith [h1, hNreal, mul_nonneg hCv (Nat.cast_nonneg k)]
  have hsat : satExp (N : ℝ) ≤ (c : ℝ) * satExp (k : ℝ) + (d : ℝ) :=
    hc (k : ℝ) (N : ℝ) (Nat.cast_nonneg k) (Nat.cast_nonneg N) hN_le
  have h2N := two_rpow_satExp_le (C := Csat) (c := c) (d := d) (N := N) (k := k) hsat
  have h2d := two_rpow_le_pow S Csat d
  have hin := sat_input_le hn hN hL hT
  have hpoly : ((N : ℝ) + L + 2) ^ Csat ≤ ((S : ℝ) + 2) ^ ((Cv + Cc + 2 + 3 * (Ck + 1)) * Csat) := by
    have h := pow_le_pow_left₀ (by positivity) hin Csat
    rw [← pow_mul] at h
    exact h
  have hcC : Csat * c ≤ Csat * c + (Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hexp' : ((Csat * c : ℕ) : ℝ) * satExp (k : ℝ)
      ≤ ((Csat * c + (Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d : ℕ) : ℝ) * satExp (k : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcC) hX
  have hnat : (Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d
      ≤ Csat * c + (Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d :=
    Nat.add_le_add_right (Nat.le_add_left _ _) _
  calc ((N : ℝ) + L + 2) ^ Csat * 2 ^ ((Csat : ℝ) * satExp (N : ℝ))
      ≤ ((S : ℝ) + 2) ^ ((Cv + Cc + 2 + 3 * (Ck + 1)) * Csat)
          * (2 ^ (((Csat * c : ℕ) : ℝ) * satExp (k : ℝ)) * 2 ^ ((Csat : ℝ) * (d : ℝ))) :=
        mul_le_mul hpoly h2N (by positivity) (by positivity)
    _ ≤ ((S : ℝ) + 2) ^ ((Cv + Cc + 2 + 3 * (Ck + 1)) * Csat)
          * (2 ^ (((Csat * c : ℕ) : ℝ) * satExp (k : ℝ)) * ((S : ℝ) + 2) ^ (Csat * d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2d (by positivity)) (by positivity)
    _ = 2 ^ (((Csat * c : ℕ) : ℝ) * satExp (k : ℝ))
          * ((S : ℝ) + 2) ^ ((Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d) := by
        rw [pow_add]; ring
    _ ≤ 2 ^ (((Csat * c + (Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d : ℕ) : ℝ) * satExp (k : ℝ))
          * ((S : ℝ) + 2) ^ (Csat * c + (Cv + Cc + 2 + 3 * (Ck + 1)) * Csat + Csat * d) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp')
          (pow_le_pow_right₀ hQ1 hnat) (by positivity) (by positivity)

-- proof of `bound_mono` by claude-haiku (fallback, compile round 1)
/-- The final bound is monotone in the constant: `Real.rpow_le_rpow_of_exponent_le`
(`satExp_nonneg`), `pow_le_pow_right₀`, `mul_le_mul`. -/
theorem bound_mono {C C' : ℕ} (h : C ≤ C') (S k : ℕ) :
    (2 : ℝ) ^ (C * satExp k) * ((S : ℝ) + 2) ^ C ≤ 2 ^ (C' * satExp k) * ((S : ℝ) + 2) ^ C' := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hs : 0 ≤ satExp (k : ℝ) := satExp_nonneg (Nat.cast_nonneg k)
  have hA : (2:ℝ) ^ ((C:ℝ) * satExp k) ≤ 2 ^ ((C':ℝ) * satExp k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs)
  have hB : ((S:ℝ) + 2) ^ C ≤ ((S:ℝ) + 2) ^ C' :=
    pow_le_pow_right₀ (by linarith) h
  have hA0 : (0:ℝ) ≤ (2:ℝ) ^ ((C:ℝ) * satExp k) := Real.rpow_nonneg (by norm_num) _
  have hB0 : (0:ℝ) ≤ ((S:ℝ) + 2) ^ C := pow_nonneg (by linarith) _
  exact mul_le_mul hA hB hB0 (le_trans hA0 hA)

-- proof of `poly_le_bound` by claude-haiku (fallback, compile round 1)
/-- A polynomial is below the bound: `2^(P satExp k) ≥ 1`
(`Real.one_le_rpow`, `satExp_nonneg`) and `pow_le_pow_right₀`. -/
theorem poly_le_bound {e P : ℕ} (h : e ≤ P) (S k : ℕ) :
    ((S : ℝ) + 2) ^ e ≤ 2 ^ (P * satExp k) * ((S : ℝ) + 2) ^ P := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have h1 : ((S : ℝ) + 2) ^ e ≤ ((S : ℝ) + 2) ^ P := pow_le_pow_right₀ (by linarith) h
  have h2 : (1:ℝ) ≤ 2 ^ ((P : ℝ) * satExp k) :=
    Real.one_le_rpow (by norm_num)
      (mul_nonneg (Nat.cast_nonneg P) (satExp_nonneg (Nat.cast_nonneg k)))
  have h3 : (0:ℝ) ≤ ((S : ℝ) + 2) ^ P := pow_nonneg (by linarith) _
  calc ((S : ℝ) + 2) ^ e ≤ ((S : ℝ) + 2) ^ P := h1
    _ = 1 * ((S : ℝ) + 2) ^ P := (one_mul _).symm
    _ ≤ 2 ^ ((P : ℝ) * satExp k) * ((S : ℝ) + 2) ^ P := mul_le_mul_of_nonneg_right h2 h3

-- proof of `four_mul_bound_le` by claude-haiku (fallback, compile round 1)
/-- Four terms fit in the bound with `P + 2`: `4 ≤ (S+2)^2` and `bound_mono`
for the exponential factor (`pow_add`). -/
theorem four_mul_bound_le (P S k : ℕ) :
    4 * ((2 : ℝ) ^ (P * satExp k) * ((S : ℝ) + 2) ^ P) ≤
      2 ^ ((P + 2 : ℕ) * satExp k) * ((S : ℝ) + 2) ^ (P + 2) := by
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have hs : 0 ≤ satExp (k : ℝ) := satExp_nonneg (Nat.cast_nonneg k)
  have hA : (0:ℝ) ≤ 2 ^ ((P : ℝ) * satExp k) := Real.rpow_nonneg (by norm_num) _
  have hB : (0:ℝ) ≤ ((S : ℝ) + 2) ^ P := pow_nonneg (by linarith) _
  have hD0 : (0:ℝ) ≤ ((S : ℝ) + 2) ^ 2 := by positivity
  have hsq : (4:ℝ) ≤ ((S : ℝ) + 2) ^ 2 := by nlinarith
  have hq : (1:ℝ) ≤ 2 ^ (2 * satExp k) := Real.one_le_rpow (by norm_num) (by linarith)
  rw [show ((P + 2 : ℕ) : ℝ) * satExp k = (P : ℝ) * satExp k + 2 * satExp k by push_cast; ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), pow_add]
  nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg hA hB),
    mul_le_mul_of_nonneg_right hq (mul_nonneg (mul_nonneg hA hB) hD0)]

namespace Proved

theorem pvcAdmissible_exists : ∃ M : Model PVCOps ℕ, PVCAdmissible M := by
  exact ⟨trivModel, trivModel_admissible⟩

theorem pvc_correct_and_time (M : Model PVCOps ℕ) (hM : PVCAdmissible M) :
    ∃ C : ℕ, ∀ (G : Graph) (k : ℕ),
      ((pvc G k).eval M = true ↔ G.PVCYes k) ∧
      (((pvc G k).time M : ℕ) : ℝ) ≤ 2 ^ (C * satExp k) * ((G.size : ℝ) + 2) ^ C := by
  obtain ⟨Ck, hk⟩ := hM.kernel_cost
  obtain ⟨Csat, hsat⟩ := hM.count_cost 1
  obtain ⟨Cs, hs⟩ := hM.step_cost
  obtain ⟨C1, hC1⟩ := sat_term_le Csat 1 2 Ck
  refine ⟨Cs * (Ck + 2) + Ck + C1 + 2, fun G k => ⟨pvc_correct M hM G k, ?_⟩⟩
  have h4 := four_mul_bound_le (Cs * (Ck + 2) + Ck + C1) G.size k
  have hX0 : (0 : ℝ) ≤ 2 ^ (((Cs * (Ck + 2) + Ck + C1 : ℕ) : ℝ) * satExp k) *
      ((G.size : ℝ) + 2) ^ (Cs * (Ck + 2) + Ck + C1) := by positivity
  have hCs : Cs ≤ Cs * (Ck + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hstepG := le_trans (hs G) (poly_le_bound (e := Cs) (P := Cs * (Ck + 2) + Ck + C1)
    (by omega) G.size k)
  have hker := le_trans (hk G k).1 (poly_le_bound (e := Ck) (P := Cs * (Ck + 2) + Ck + C1)
    (by omega) G.size k)
  rcases hK : M.evalQuery (PVCOps.kernel G k) with _ | K
  · rw [pvc_time_none M G k hK]
    push_cast at h4 hX0 hstepG hker ⊢
    linarith
  · obtain ⟨hk', hn', -⟩ := hM.kernel_some G k K hK
    have hT := (hk G k).2 K hK
    have hstepK := le_trans (hs K.G') (le_trans (pow_compose_le hT Cs)
      (poly_le_bound (e := Cs * (Ck + 2)) (P := Cs * (Ck + 2) + Ck + C1) (by omega) G.size k))
    obtain ⟨hw, hvl, hlen⟩ := Proved.pvcCNF_wellformed K.G'
    have hcoef : CoeffLe [sizeForm K.G'.n] 1 := by
      intro a ha x hx
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [sizeForm, List.mem_replicate] at hx
      omega
    have hsat1 := hsat K.G'.n (pvcCNF K.G') [sizeForm K.G'.n] 1 hw hvl (by simp)
      (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; simp [sizeForm]) hcoef
    have hL : (pvcCNF K.G').length + K.G'.n ≤ 2 * (K.G'.n + 1) ^ 3 := by
      have h1 : K.G'.n ^ 3 ≤ (K.G'.n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) 3
      have h3 : K.G'.n + 1 ≤ (K.G'.n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      omega
    have hsat2 := hC1 G.size K.G'.size K.G'.n k K.G'.n ((pvcCNF K.G').length + K.G'.n)
      (Nat.le_add_right _ _) hn' (by omega) hL hT
    have hsat1' : (M.cost (PVCOps.count K.G'.n (pvcCNF K.G') [sizeForm K.G'.n]) : ℝ) ≤
        ((K.G'.n : ℝ) + (((pvcCNF K.G').length + K.G'.n : ℕ) : ℝ) + 2) ^ Csat *
          2 ^ (Csat * satExp K.G'.n) := by
      refine le_trans hsat1 (le_of_eq ?_)
      push_cast; ring_nf
    have hsat3 := le_trans hsat1' (le_trans hsat2
      (bound_mono (C := C1) (C' := Cs * (Ck + 2) + Ck + C1) (by omega) G.size k))
    rw [pvc_time_some M G k K hK]
    push_cast at h4 hX0 hstepG hker hstepK hsat3 ⊢
    linarith

end Proved

end SubexpDeletion
