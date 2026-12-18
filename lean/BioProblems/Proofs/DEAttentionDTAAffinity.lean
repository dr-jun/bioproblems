import BioProblems.Statements.DEAttentionDTAAffinity

/-!
# Verified Proofs: DEAttentionDTA Architectural Collapse, AdamW & Eq. (22) SD Errata Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.DEAttentionDTAAffinity` for Chen et al. (2024),
*Bioinformatics* 40(6), btae319 (`DOI: 10.1093/bioinformatics/btae319`).
-/

namespace BioProblems.Proofs.DEAttentionDTAAffinity

open BioProblems.Statements.DEAttentionDTAAffinity

private lemma sigmoid_bounds (z : ℝ) : 0 < sigmoid z ∧ sigmoid z < 1 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hden : 1 < 1 + Real.exp (-z) := by linarith
  have hden_pos : 0 < 1 + Real.exp (-z) := by linarith
  constructor
  · exact inv_pos.mpr hden_pos
  · rw [inv_lt_one_iff₀]
    right
    exact hden

private lemma sigmoid_hasDerivAt (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  unfold sigmoid
  have hlin : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-z) * (-1)) z := hlin.exp
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (Real.exp (-z) * (-1)) z :=
    hexp.const_add 1
  have hne : 1 + Real.exp (-z) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-z)])
  have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-x))⁻¹)
      (-(Real.exp (-z) * (-1)) / (1 + Real.exp (-z)) ^ 2) z := hden.inv hne
  have hder : -(Real.exp (-z) * (-1)) / (1 + Real.exp (-z)) ^ 2 =
      (1 + Real.exp (-z))⁻¹ * (1 - (1 + Real.exp (-z))⁻¹) := by
    field_simp [hne]
    ring
  simpa only [hder] using hinv

private lemma prelu_decomp (a x : ℝ) :
    prelu a x = ((1 + a) / 2) * x + ((1 - a) / 2) * |x| := by
  unfold prelu
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_right hx, min_eq_left hx, abs_of_nonneg hx]
    ring
  · have hx' : x ≤ 0 := le_of_lt hx
    rw [max_eq_left hx', min_eq_right hx', abs_of_neg hx]
    ring

theorem solution_highway_prelu_and_attention_operators :
    TargetHighwayPReLUAndAttentionOperators := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f u z
    rcases sigmoid_bounds z with ⟨hs0, hs1⟩
    have hderiv := sigmoid_hasDerivAt z
    have hquad : sigmoid z * (1 - sigmoid z) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sigmoid z - 1 / 2)]
    have hs0_val : sigmoid 0 * (1 - sigmoid 0) = 1 / 4 := by
      unfold sigmoid
      simp only [neg_zero, Real.exp_zero]
      norm_num
    refine ⟨hs0, hs1, hderiv, hquad, hs0_val, ?_, ?_, ?_⟩
    · unfold highwayStep
      have h1 : min f (max 0 u) ≤ f := min_le_left _ _
      have h2 : min f (max 0 u) ≤ max 0 u := min_le_right _ _
      nlinarith
    · unfold highwayStep
      have h1 : f ≤ max f (max 0 u) := le_max_left _ _
      have h2 : max 0 u ≤ max f (max 0 u) := le_max_right _ _
      nlinarith
    · intro hf
      unfold highwayStep
      have hru : 0 ≤ max 0 u := le_max_left 0 u
      nlinarith
  · intro a x y c
    refine ⟨prelu_decomp a x, ?_, ?_, ?_, ?_⟩
    · intro hc
      rw [prelu_decomp, prelu_decomp, abs_mul, abs_of_nonneg hc]
      ring
    · have hM1 : 1 ≤ max 1 |a| := le_max_left 1 |a|
      have hMa : |a| ≤ max 1 |a| := le_max_right 1 |a|
      unfold prelu
      rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
      · rw [max_eq_right hx, min_eq_left hx, max_eq_right hy, min_eq_left hy]
        simp only [mul_zero, add_zero]
        exact le_mul_of_one_le_left (abs_nonneg _) hM1
      · have hy' : y ≤ 0 := le_of_lt hy
        rw [max_eq_right hx, min_eq_left hx, max_eq_left hy', min_eq_right hy']
        simp only [mul_zero, add_zero, zero_add]
        have htri : |x - a * y| ≤ |x| + |a * y| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-(a * y))
        rw [abs_mul, abs_of_nonneg hx, abs_of_neg hy] at htri
        rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
        nlinarith
      · have hx' : x ≤ 0 := le_of_lt hx
        rw [max_eq_left hx', min_eq_right hx', max_eq_right hy, min_eq_left hy]
        simp only [mul_zero, add_zero, zero_add]
        have htri : |a * x - y| ≤ |a * x| + |y| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (a * x) (-y)
        rw [abs_mul, abs_of_neg hx, abs_of_nonneg hy] at htri
        rw [abs_of_neg (by linarith : x - y < 0)]
        nlinarith
      · have hx' : x ≤ 0 := le_of_lt hx
        have hy' : y ≤ 0 := le_of_lt hy
        rw [max_eq_left hx', min_eq_right hx', max_eq_left hy', min_eq_right hy']
        simp only [zero_add]
        have hfac : |a * x - a * y| = |a| * |x - y| := by
          rw [← mul_sub, abs_mul]
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hMa (abs_nonneg _)
    · intro ha
      unfold prelu
      rcases le_or_gt 0 x with hx | hx
      · rw [max_eq_right hx, min_eq_left hx, mul_zero, add_zero,
            max_eq_right hx, min_eq_left hx, mul_zero, add_zero]
      · have hx' : x ≤ 0 := le_of_lt hx
        have hax : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hx'
        rw [max_eq_left hx', min_eq_right hx', zero_add,
            max_eq_left hax, min_eq_right hax, zero_add]
        field_simp [ne_of_gt ha]
    · intro hx
      unfold prelu
      rw [max_eq_left hx, zero_mul, add_zero]
  · intro a ha x y hxy
    unfold prelu
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [max_eq_right hx, min_eq_left hx, max_eq_right hy, min_eq_left hy]
      linarith
    · linarith
    · have hx' : x ≤ 0 := le_of_lt hx
      rw [max_eq_left hx', min_eq_right hx', max_eq_right hy, min_eq_left hy]
      have hneg : a * x < 0 := mul_neg_of_pos_of_neg ha hx
      linarith
    · have hx' : x ≤ 0 := le_of_lt hx
      have hy' : y ≤ 0 := le_of_lt hy
      rw [max_eq_left hx', min_eq_right hx', max_eq_left hy', min_eq_right hy']
      nlinarith
  · intro a
    constructor
    · intro hconv
      have h := hconv 1 (-1) (1 / 2) (by norm_num) (by norm_num)
      rw [prelu_decomp, prelu_decomp, prelu_decomp] at h
      have h0 : (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * (-1) = 0 := by norm_num
      rw [h0] at h
      norm_num at h
      linarith
    · intro ha x y t ht0 ht1
      rw [prelu_decomp, prelu_decomp, prelu_decomp]
      have h1mt : 0 ≤ 1 - t := by linarith
      have htri : |t * x + (1 - t) * y| ≤ t * |x| + (1 - t) * |y| := by
        calc |t * x + (1 - t) * y|
            ≤ |t * x| + |(1 - t) * y| := abs_add_le _ _
          _ = |t| * |x| + |1 - t| * |y| := by rw [abs_mul, abs_mul]
          _ = t * |x| + (1 - t) * |y| := by rw [abs_of_nonneg ht0, abs_of_nonneg h1mt]
      have hcoeff : 0 ≤ (1 - a) / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left htri hcoeff
      linarith
  · intro n hn z v c M
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hZpos : 0 < ∑ k : Fin n, Real.exp (z k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos (z k)) Finset.univ_nonempty
    have hZne : ∑ k : Fin n, Real.exp (z k) ≠ 0 := ne_of_gt hZpos
    have hwpos : ∀ j : Fin n, 0 < softmaxWeight z j := fun j =>
      div_pos (Real.exp_pos (z j)) hZpos
    have hwsum : ∑ j : Fin n, softmaxWeight z j = 1 := by
      unfold softmaxWeight
      rw [← Finset.sum_div, div_self hZne]
    refine ⟨hwpos, hwsum, ?_, ?_⟩
    · intro j
      unfold softmaxWeight
      have hnum : Real.exp (z j + c) = Real.exp (z j) * Real.exp c := Real.exp_add (z j) c
      have hden : ∑ k : Fin n, Real.exp (z k + c) =
          (∑ k : Fin n, Real.exp (z k)) * Real.exp c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Real.exp_add (z k) c
      rw [hnum, hden, mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos c))]
    · intro _hM hv
      calc |∑ j : Fin n, softmaxWeight z j * v j|
          ≤ ∑ j : Fin n, |softmaxWeight z j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, softmaxWeight z j * |v j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_pos (hwpos j)]
        _ ≤ ∑ j : Fin n, softmaxWeight z j * M := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hv j) (le_of_lt (hwpos j))
        _ = (∑ j : Fin n, softmaxWeight z j) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [hwsum, one_mul]

private lemma crossBeta_eq_mean_dot {LP LS E : ℕ}
    (P : Fin LP → Fin E → ℝ) (S : Fin LS → Fin E → ℝ) (i : Fin LP) :
    crossBeta P S i = ∑ e : Fin E, P i e * ligandMean S e := by
  unfold crossBeta crossAlpha ligandMean
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem solution_cross_attention_rank_one_collapse :
    TargetCrossAttentionRankOneCollapse := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro LP LS E P S i
    exact crossBeta_eq_mean_dot P S i
  · intro LP LS E P S σ
    ext i
    rw [crossBeta_eq_mean_dot, crossBeta_eq_mean_dot]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    unfold ligandMean
    congr 1
    exact Equiv.sum_comp σ (fun j => S j e)
  · intro LP LS E P S S' hmean
    ext i
    rw [crossBeta_eq_mean_dot, crossBeta_eq_mean_dot, hmean]
  · let S : Fin 2 → Fin 2 → ℝ :=
      fun j e => if j = 0 then (if e = 0 then 1 else 0) else (if e = 0 then -1 else 2)
    let S' : Fin 2 → Fin 2 → ℝ :=
      fun _ e => if e = 0 then 0 else 1
    refine ⟨S, S', ?_, ?_, ?_⟩
    · intro heq
      have h00 : S 0 0 = S' 0 0 := congrFun (congrFun heq 0) 0
      simp only [S, S', ↓reduceIte] at h00
      norm_num at h00
    · let P : Fin 2 → Fin 2 → ℝ := fun i e => if i = e then 1 else 0
      refine ⟨P, ?_⟩
      intro heq
      have h00 : crossAlpha P S 0 0 = crossAlpha P S' 0 0 := congrFun (congrFun heq 0) 0
      unfold crossAlpha at h00
      simp only [Fin.sum_univ_two, P, S, S', ↓reduceIte] at h00
      norm_num at h00
    · intro LP P
      ext i
      rw [crossBeta_eq_mean_dot, crossBeta_eq_mean_dot]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      unfold ligandMean
      simp only [Fin.sum_univ_two, S, S']
      fin_cases e <;> norm_num
  · norm_num

private lemma emaRec_const (β g : ℝ) (t : ℕ) :
    emaRec β (fun _ => g) t = (1 - β ^ t) * g := by
  induction t with
  | zero =>
    unfold emaRec
    ring
  | succ t ih =>
    unfold emaRec
    rw [ih]
    ring

theorem solution_published_adamw_double_decay_and_eps_audit :
    TargetPublishedAdamWDoubleDecayAndEpsAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β g t
    refine ⟨emaRec_const β g t, ?_⟩
    intro hβ0 hβ1 ht
    unfold emaHat
    rw [emaRec_const]
    have hpow_lt : β ^ t < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
    have hden_ne : 1 - β ^ t ≠ 0 := ne_of_gt (sub_pos.mpr hpow_lt)
    field_simp [hden_ne]
  · intro x0 w lam eta alpha eps hx0 hw heta halpha heps
    have htrue : adamwTrueStep1 x0 0 lam eta alpha eps = (1 - eta * lam) * x0 := by
      unfold adamwTrueStep1
      ring
    have hprint : adamwPrintedStep1 x0 0 w lam eta alpha eps =
        (1 - eta * lam) * x0 - eta * alpha * w * x0 / Real.sqrt (w ^ 2 * x0 ^ 2 + eps) := by
      unfold adamwPrintedStep1
      dsimp only
      have hsq : (0 + w * x0) ^ 2 + eps = w ^ 2 * x0 ^ 2 + eps := by ring
      rw [hsq]
      ring
    refine ⟨htrue, hprint, ?_⟩
    rw [htrue, hprint]
    have hrad : 0 < w ^ 2 * x0 ^ 2 + eps := by positivity
    have hsqrt : 0 < Real.sqrt (w ^ 2 * x0 ^ 2 + eps) := Real.sqrt_pos.mpr hrad
    have hnum : 0 < eta * alpha * w * x0 := mul_pos (mul_pos (mul_pos heta halpha) hw) hx0
    have hterm : 0 < eta * alpha * w * x0 / Real.sqrt (w ^ 2 * x0 ^ 2 + eps) :=
      div_pos hnum hsqrt
    linarith
  · intro x0 x0' w eta alpha eps hx0 hxlt hw heta halpha heps
    have hnum : 0 < eta * alpha * w := mul_pos (mul_pos heta halpha) hw
    have hrad1 : 0 < w ^ 2 * x0 ^ 2 + eps := by positivity
    have hrad_lt : w ^ 2 * x0 ^ 2 + eps < w ^ 2 * x0' ^ 2 + eps := by
      have hsq : x0 ^ 2 < x0' ^ 2 := by nlinarith
      have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw
      nlinarith
    have hsqrt_lt : Real.sqrt (w ^ 2 * x0 ^ 2 + eps) < Real.sqrt (w ^ 2 * x0' ^ 2 + eps) :=
      Real.sqrt_lt_sqrt (le_of_lt hrad1) hrad_lt
    have hsqrt1 : 0 < Real.sqrt (w ^ 2 * x0 ^ 2 + eps) := Real.sqrt_pos.mpr hrad1
    exact div_lt_div_of_pos_left hnum hsqrt1 hsqrt_lt
  · refine ⟨?_, ?_, by norm_num⟩
    · unfold adamwTrueStep1
      norm_num
    · unfold adamwPrintedStep1
      dsimp only
      have h4 : Real.sqrt ((0 + 1 * (1 : ℝ)) ^ 2 + 3) = 2 := by
        have h : (0 + 1 * (1 : ℝ)) ^ 2 + 3 = 2 ^ 2 := by norm_num
        rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4]
      norm_num
  · intro s eps hs heps0 heps1
    have hsqrt_nonneg : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
    have hrhs_nonneg : 0 ≤ Real.sqrt s + eps := by linarith
    have hs_add_nonneg : 0 ≤ s + eps := by linarith
    have hsq_id : (Real.sqrt (s + eps)) ^ 2 - (Real.sqrt s + eps) ^ 2 =
        eps * (1 - eps - 2 * Real.sqrt s) := by
      rw [Real.sq_sqrt hs_add_nonneg]
      have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hlt
        have hsq_lt : (Real.sqrt s + eps) ^ 2 < (Real.sqrt (s + eps)) ^ 2 := by nlinarith
        nlinarith
      · intro hlt
        have hsq_lt : (Real.sqrt s + eps) ^ 2 < (Real.sqrt (s + eps)) ^ 2 := by nlinarith
        nlinarith [Real.sqrt_nonneg (s + eps)]
    · constructor
      · intro heq
        have hsq_eq : (Real.sqrt (s + eps)) ^ 2 = (Real.sqrt s + eps) ^ 2 := by rw [heq]
        nlinarith
      · intro heq
        have hsq_eq : (Real.sqrt (s + eps)) ^ 2 = (Real.sqrt s + eps) ^ 2 := by nlinarith
        nlinarith [Real.sqrt_nonneg (s + eps)]
    · constructor
      · intro hlt
        have hsq_lt : (Real.sqrt (s + eps)) ^ 2 < (Real.sqrt s + eps) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (s + eps)]
        nlinarith
      · intro hlt
        have hsq_lt : (Real.sqrt (s + eps)) ^ 2 < (Real.sqrt s + eps) ^ 2 := by nlinarith
        nlinarith [Real.sqrt_nonneg (s + eps)]
  · dsimp only
    rw [zero_add, Real.sqrt_zero, zero_add]
    have hpow : (10 : ℝ) ^ (-(8 : ℤ)) = ((10 : ℝ) ^ (-(4 : ℤ))) ^ 2 := by norm_num
    have hpos4 : (0 : ℝ) ≤ (10 : ℝ) ^ (-(4 : ℤ)) := by norm_num
    rw [hpow, Real.sqrt_sq hpos4]
    norm_num

private lemma sum_sq_le_sq_sum_nonneg {N : ℕ} (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i : Fin N, a i ^ 2 ≤ (∑ i : Fin N, a i) ^ 2 := by
  have hterm : ∀ i : Fin N, a i ^ 2 ≤ a i * ∑ j : Fin N, a j := by
    intro i
    have hle : a i ≤ ∑ j : Fin N, a j :=
      Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (ha i)
  calc ∑ i : Fin N, a i ^ 2
      ≤ ∑ i : Fin N, a i * ∑ j : Fin N, a j := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin N, a i) * ∑ j : Fin N, a j := (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin N, a i) ^ 2 := (sq _).symm

private lemma sum_sub_sampleMean {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    ∑ i : Fin N, (v i - sampleMean v) = 0 := by
  unfold sampleMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNne]
  ring

theorem solution_metrics_and_published_eq22_sd_audit :
    TargetMetricsAndPublishedEq22SDAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) MAE–RMSE sandwich
    intro N hN y yhat
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hmae_nonneg : 0 ≤ mae y yhat := by
      unfold mae
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    refine ⟨hmae_nonneg, ?_, ?_⟩
    · -- MAE ≤ RMSE via Cauchy–Schwarz `(∑ 1 * |d_i|)^2 ≤ N * ∑ d_i^2`
      unfold mae rmse
      apply Real.le_sqrt_of_sq_le
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ => (1 : ℝ)) (fun i => |y i - yhat i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hsq : ((1 / (N : ℝ)) * ∑ i : Fin N, |y i - yhat i|) ^ 2 =
          (∑ i : Fin N, |y i - yhat i|) ^ 2 / (N : ℝ) ^ 2 := by ring
      rw [hsq, div_le_iff₀ (sq_pos_of_pos hNpos)]
      have hmul : (1 / (N : ℝ)) * (∑ i : Fin N, (y i - yhat i) ^ 2) * (N : ℝ) ^ 2 =
          (N : ℝ) * ∑ i : Fin N, (y i - yhat i) ^ 2 := by
        field_simp [hNne]
      linarith
    · -- RMSE ≤ √N * MAE via `∑ |d_i|^2 ≤ (∑ |d_i|)^2`
      unfold mae rmse
      have hsum_sq : ∑ i : Fin N, (y i - yhat i) ^ 2 ≤ (∑ i : Fin N, |y i - yhat i|) ^ 2 := by
        have h := sum_sq_le_sq_sum_nonneg (fun i => |y i - yhat i|) (fun i => abs_nonneg _)
        simpa only [sq_abs] using h
      have hrhs_nonneg : 0 ≤ Real.sqrt (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, |y i - yhat i|) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _))
      rw [← Real.sqrt_sq hrhs_nonneg]
      apply Real.sqrt_le_sqrt
      have hrhs_sq : (Real.sqrt (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, |y i - yhat i|)) ^ 2 =
          (1 / (N : ℝ)) * (∑ i : Fin N, |y i - yhat i|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)]
        field_simp [hNne]
      rw [hrhs_sq]
      exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  · -- (b) Consistency Index (CI) properties
    intro N y yhat hne
    have hcard_pos : (0 : ℝ) < ((orderedPairs y).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcard_ne : ((orderedPairs y).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hkern_bounds : ∀ u v : ℝ, 0 ≤ ciKernel u v ∧ ciKernel u v ≤ 1 := by
      intro u v
      unfold ciKernel
      split_ifs <;> norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold concordanceIndex
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => (hkern_bounds _ _).1)
    · unfold concordanceIndex
      have hsum_le : ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2) ≤
          ((orderedPairs y).card : ℝ) := by
        calc ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2)
            ≤ ∑ _p ∈ orderedPairs y, (1 : ℝ) := Finset.sum_le_sum fun p _ => (hkern_bounds _ _).2
          _ = ((orderedPairs y).card : ℝ) := by simp
      have h1 : (1 / ((orderedPairs y).card : ℝ)) * ((orderedPairs y).card : ℝ) = 1 :=
        one_div_mul_cancel hcard_ne
      calc (1 / ((orderedPairs y).card : ℝ)) *
              ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2)
          ≤ (1 / ((orderedPairs y).card : ℝ)) * ((orderedPairs y).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := h1
    · intro c
      unfold concordanceIndex ciKernel
      simp only [lt_self_iff_false, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_ne]
    · intro φ hφ
      unfold concordanceIndex
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold ciKernel
      simp only [Function.comp_apply, hφ.lt_iff_lt, hφ.injective.eq_iff]
    · unfold concordanceIndex
      have hkern_neg : ∀ u v : ℝ, ciKernel (-u) (-v) = 1 - ciKernel u v := by
        intro u v
        unfold ciKernel
        rcases lt_trichotomy v u with hlt | heq | hgt
        · have h1 : ¬ (-v < -u) := by linarith
          have h2 : -u ≠ -v := by linarith
          rw [if_pos hlt, if_neg h1, if_neg h2]
          norm_num
        · have h1 : ¬ (-v < -u) := by linarith
          have h2 : ¬ (v < u) := by linarith
          have h3 : -u = -v := by linarith
          rw [if_neg h2, if_pos heq.symm, if_neg h1, if_pos h3]
          norm_num
        · have h1 : -v < -u := by linarith
          have h2 : ¬ (v < u) := by linarith
          have h3 : u ≠ v := by linarith
          rw [if_pos h1, if_neg h2, if_neg h3]
          norm_num
      have hsum_neg : ∑ p ∈ orderedPairs y, ciKernel (-yhat p.1) (-yhat p.2) =
          ((orderedPairs y).card : ℝ) - ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2) := by
        calc ∑ p ∈ orderedPairs y, ciKernel (-yhat p.1) (-yhat p.2)
            = ∑ p ∈ orderedPairs y, (1 - ciKernel (yhat p.1) (yhat p.2)) :=
              Finset.sum_congr rfl fun p _ => hkern_neg _ _
          _ = (∑ _p ∈ orderedPairs y, (1 : ℝ)) -
                ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2) := Finset.sum_sub_distrib _ _
          _ = ((orderedPairs y).card : ℝ) -
                ∑ p ∈ orderedPairs y, ciKernel (yhat p.1) (yhat p.2) := by simp
      rw [hsum_neg]
      field_simp [hcard_ne]
  · -- (c1) Refutation of printed Eq. (22): identically 0 under any OLS intercept
    intro N hN y yhat a
    unfold sdPrintedRadicand
    have hsum_y : ∑ i : Fin N, (y i - sampleMean y) = 0 := sum_sub_sampleMean (by omega) y
    have hsum_h : ∑ i : Fin N, (yhat i - sampleMean yhat) = 0 := sum_sub_sampleMean (by omega) yhat
    have hrewrite : ∑ i : Fin N, (y i - (a * yhat i + (sampleMean y - a * sampleMean yhat))) =
        (∑ i : Fin N, (y i - sampleMean y)) - a * (∑ i : Fin N, (yhat i - sampleMean yhat)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrewrite, hsum_y, hsum_h]
    ring
  · -- (c2) Negative radicand witness for non-OLS fit
    dsimp only
    unfold sdPrintedRadicand sdCorrected
    have hrad : (1 / (((2 : ℕ) : ℝ) - 1)) * ∑ i : Fin 2, ((fun _ : Fin 2 => (0 : ℝ)) i - (1 * (fun _ : Fin 2 => (1 : ℝ)) i + 0)) = -2 := by
      simp only [Fin.sum_univ_two, Nat.cast_ofNat]
      norm_num
    have hcorr : Real.sqrt ((1 / (((2 : ℕ) : ℝ) - 1)) * ∑ i : Fin 2, ((fun _ : Fin 2 => (0 : ℝ)) i - (1 * (fun _ : Fin 2 => (1 : ℝ)) i + 0)) ^ 2) =
        Real.sqrt 2 := by
      congr 1
      simp only [Fin.sum_univ_two, Nat.cast_ofNat]
      norm_num
    refine ⟨hrad, by linarith, hcorr, ?_⟩
    rw [hcorr]
    exact Real.sqrt_pos.mpr (by norm_num)
  · -- (d) Corrected Eq. (22) & Pearson R: `|R| ≤ 1`, `SD_corr² = s_y² (1 - R²)`, and RMSE bound
    intro N hN y yhat
    dsimp only
    set my := sampleMean y
    set mh := sampleMean yhat
    set Syy := ∑ i : Fin N, (y i - my) ^ 2
    set Sxx := ∑ i : Fin N, (yhat i - mh) ^ 2
    set Sxy := ∑ i : Fin N, (y i - my) * (yhat i - mh)
    intro hSyy hSxx
    set aStar := Sxy / Sxx
    set bStar := my - aStar * mh
    have hSxx_ne : Sxx ≠ 0 := ne_of_gt hSxx
    have hSyy_ne : Syy ≠ 0 := ne_of_gt hSyy
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hN1_pos
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Exact OLS residual sum of squares identity: `RSS* = Syy - Sxy² / Sxx`
    have hRSS_eq : ∑ i : Fin N, (y i - (aStar * yhat i + bStar)) ^ 2 = Syy - Sxy ^ 2 / Sxx := by
      have hterm : ∀ i : Fin N, (y i - (aStar * yhat i + bStar)) ^ 2 =
          (y i - my) ^ 2 - 2 * aStar * ((y i - my) * (yhat i - mh)) +
            aStar ^ 2 * (yhat i - mh) ^ 2 := by
        intro i
        dsimp only [bStar]
        ring
      calc ∑ i : Fin N, (y i - (aStar * yhat i + bStar)) ^ 2
          = ∑ i : Fin N, ((y i - my) ^ 2 - 2 * aStar * ((y i - my) * (yhat i - mh)) +
              aStar ^ 2 * (yhat i - mh) ^ 2) := Finset.sum_congr rfl fun i _ => hterm i
        _ = Syy - 2 * aStar * Sxy + aStar ^ 2 * Sxx := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Syy, Sxy, Sxx]
        _ = Syy - Sxy ^ 2 / Sxx := by
            dsimp only [aStar]
            field_simp [hSxx_ne]
            ring
    have hRSS_nonneg : 0 ≤ ∑ i : Fin N, (y i - (aStar * yhat i + bStar)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hCS : Sxy ^ 2 ≤ Syy * Sxx := by
      have h0 : 0 ≤ Syy - Sxy ^ 2 / Sxx := hRSS_eq ▸ hRSS_nonneg
      have h1 : Sxy ^ 2 / Sxx ≤ Syy := by linarith
      exact (div_le_iff₀ hSxx).mp h1
    have hR_sq : pearsonR y yhat ^ 2 = Sxy ^ 2 / (Syy * Sxx) := by
      unfold pearsonR
      dsimp only
      change (Sxy / (Real.sqrt Syy * Real.sqrt Sxx)) ^ 2 = Sxy ^ 2 / (Syy * Sxx)
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hSyy), Real.sq_sqrt (le_of_lt hSxx)]
    refine ⟨?_, ?_, ?_⟩
    · -- `|pearsonR y yhat| ≤ 1`
      have hRsq_le : pearsonR y yhat ^ 2 ≤ 1 := by
        rw [hR_sq, div_le_one (mul_pos hSyy hSxx)]
        exact hCS
      rw [← sq_abs] at hRsq_le
      nlinarith [abs_nonneg (pearsonR y yhat)]
    · -- `sdCorrected y yhat aStar bStar ^ 2 = (Syy / (N - 1)) * (1 - pearsonR y yhat ^ 2)`
      unfold sdCorrected
      have hrad_nonneg : 0 ≤ (1 / ((N : ℝ) - 1)) *
          ∑ i : Fin N, (y i - (aStar * yhat i + bStar)) ^ 2 :=
        mul_nonneg (by positivity) hRSS_nonneg
      rw [Real.sq_sqrt hrad_nonneg, hRSS_eq, hR_sq]
      field_simp [hN1_ne, hSyy_ne, hSxx_ne]
    · -- `sdCorrected y yhat aStar bStar ≤ √(N / (N - 1)) * rmse y yhat`
      have hsum_y : ∑ i : Fin N, (y i - my) = 0 := sum_sub_sampleMean (by omega) y
      have hsum_h : ∑ i : Fin N, (yhat i - mh) = 0 := sum_sub_sampleMean (by omega) yhat
      -- Orthogonality of OLS residual to `1` and `(yhat - mh)` gives `RSS* ≤ ∑ (y i - yhat i)^2`
      have hRSS_le_sse : ∑ i : Fin N, (y i - (aStar * yhat i + bStar)) ^ 2 ≤
          ∑ i : Fin N, (y i - yhat i) ^ 2 := by
        set c0 := my - mh
        set d1 := aStar - 1
        have hdecomp : ∀ i : Fin N, (y i - yhat i) ^ 2 =
            (y i - (aStar * yhat i + bStar)) ^ 2 +
            (d1 * (yhat i - mh) + c0) ^ 2 +
            2 * d1 * ((y i - my) * (yhat i - mh) - aStar * (yhat i - mh) ^ 2) +
            2 * c0 * ((y i - my) - aStar * (yhat i - mh)) := by
          intro i
          dsimp only [bStar, c0, d1]
          ring
        have hsum_eq : ∑ i : Fin N, (y i - yhat i) ^ 2 =
            (∑ i : Fin N, (y i - (aStar * yhat i + bStar)) ^ 2) +
            (∑ i : Fin N, (d1 * (yhat i - mh) + c0) ^ 2) +
            2 * d1 * (Sxy - aStar * Sxx) +
            2 * c0 * ((∑ i : Fin N, (y i - my)) - aStar * (∑ i : Fin N, (yhat i - mh))) := by
          calc ∑ i : Fin N, (y i - yhat i) ^ 2
              = ∑ i : Fin N, ((y i - (aStar * yhat i + bStar)) ^ 2 +
                  (d1 * (yhat i - mh) + c0) ^ 2 +
                  2 * d1 * ((y i - my) * (yhat i - mh) - aStar * (yhat i - mh) ^ 2) +
                  2 * c0 * ((y i - my) - aStar * (yhat i - mh))) :=
                Finset.sum_congr rfl fun i _ => hdecomp i
            _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Sxy, Sxx]
        have horth1 : Sxy - aStar * Sxx = 0 := by
          dsimp only [aStar]
          field_simp [hSxx_ne]
          ring
        have horth2 : (∑ i : Fin N, (y i - my)) - aStar * (∑ i : Fin N, (yhat i - mh)) = 0 := by
          rw [hsum_y, hsum_h]
          ring
        have hsq_nonneg : 0 ≤ ∑ i : Fin N, (d1 * (yhat i - mh) + c0) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        rw [horth1, horth2] at hsum_eq
        linarith
      unfold sdCorrected rmse
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) / ((N : ℝ) - 1))]
      apply Real.sqrt_le_sqrt
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      have hrhs_eq : (N : ℝ) / ((N : ℝ) - 1) * ((1 / (N : ℝ)) * ∑ i : Fin N, (y i - yhat i) ^ 2) =
          (1 / ((N : ℝ) - 1)) * ∑ i : Fin N, (y i - yhat i) ^ 2 := by
        field_simp [hNne, hN1_ne]
      rw [hrhs_eq]
      exact mul_le_mul_of_nonneg_left hRSS_le_sse (by positivity)

end BioProblems.Proofs.DEAttentionDTAAffinity
