import BioProblems.Statements.TadpoleAlzheimerForecastMetrics

/-!
# Formal Proofs for TADPOLE Challenge Longitudinal Alzheimer Forecasting Metrics

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and the
verbatim published `mAUC` inner-summation erratum (`j = 1..i` instead of `j = 1..i-1`) audited
against `tadpoleWhitePaper.tex` (`arXiv:1805.03909`) for Marinescu et al. (2018).
-/

namespace BioProblems.TadpoleAlzheimerForecastMetrics

noncomputable section

open Finset

/-! ### Suite 1: Mann-Whitney Pairwise AUC Bounds & Complementary Symmetry (`Eq. 1`) -/

theorem solution_mann_whitney_pairwise_auc_bounds :
    (∀ Si ni nj : ℝ, 0 < ni → 0 < nj →
      ni * (ni + 1) / 2 ≤ Si → Si ≤ ni * (ni + 1) / 2 + ni * nj →
      0 ≤ pairwiseAUC Si ni nj ∧ pairwiseAUC Si ni nj ≤ 1) ∧
    (∀ ni nj : ℝ, 0 < ni → 0 < nj →
      pairwiseAUC (ni * (ni + 1) / 2) ni nj = 0 ∧
      pairwiseAUC (ni * (ni + 1) / 2 + ni * nj) ni nj = 1) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      0 ≤ symPairAUC a b ∧ symPairAUC a b ≤ 1 ∧ symPairAUC a b = symPairAUC b a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Si ni nj hni hnj hlo hhi
    unfold pairwiseAUC
    have hden : 0 < ni * nj := mul_pos hni hnj
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · rw [div_le_one hden]; linarith
  · intro ni nj hni hnj
    unfold pairwiseAUC
    have hden : ni * nj ≠ 0 := ne_of_gt (mul_pos hni hnj)
    constructor
    · field_simp [hden]; ring
    · field_simp [hden]; ring
  · intro a b ha0 ha1 hb0 hb1
    unfold symPairAUC
    refine ⟨by linarith, by linarith, by ring⟩

/-! ### Suite 2: Balanced Classification Accuracy Bounds & Class-Imbalance Invariance (`Eq. 3`) -/

theorem solution_bca_bounds_and_imbalance_invariance :
    (∀ tp fp tn fn : ℝ, 0 ≤ tp → 0 ≤ fp → 0 ≤ tn → 0 ≤ fn →
      0 < tp + fn → 0 < tn + fp →
      0 ≤ bca tp fp tn fn ∧ bca tp fp tn fn ≤ 1) ∧
    (∀ tp tn : ℝ, 0 < tp → 0 < tn → bca tp 0 tn 0 = 1) ∧
    (∀ p n : ℝ, 0 < p → 0 < n → bca p n 0 0 = 1 / 2 ∧ bca 0 0 n p = 1 / 2) ∧
    -- Class-prevalence scaling invariance: scaling positive class by alpha > 0 & negative by beta > 0 preserves BCA
    (∀ tp fp tn fn alpha beta : ℝ, 0 < alpha → 0 < beta →
      0 < tp + fn → 0 < tn + fp →
      bca (alpha * tp) (beta * fp) (beta * tn) (alpha * fn) = bca tp fp tn fn) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tp fp tn fn htp hfp htn hfn hpos hneg
    unfold bca
    have h1 : 0 ≤ tp / (tp + fn) := div_nonneg htp (le_of_lt hpos)
    have h2 : tp / (tp + fn) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h3 : 0 ≤ tn / (tn + fp) := div_nonneg htn (le_of_lt hneg)
    have h4 : tn / (tn + fp) ≤ 1 := (div_le_one hneg).mpr (by linarith)
    constructor <;> linarith
  · intro tp tn htp htn
    unfold bca
    rw [add_zero, add_zero, div_self (ne_of_gt htp), div_self (ne_of_gt htn)]
    norm_num
  · intro p n hp hn
    unfold bca
    constructor
    · rw [add_zero, zero_add, div_self (ne_of_gt hp), zero_div]; norm_num
    · rw [zero_add, add_zero, zero_div, div_self (ne_of_gt hn)]; norm_num
  · intro tp fp tn fn alpha beta ha hb hpos hneg
    unfold bca
    have ha0 : alpha ≠ 0 := ne_of_gt ha
    have hb0 : beta ≠ 0 := ne_of_gt hb
    have h1 : alpha * tp + alpha * fn = alpha * (tp + fn) := by ring
    have h2 : beta * tn + beta * fp = beta * (tn + fp) := by ring
    rw [h1, h2, mul_div_mul_left _ _ ha0, mul_div_mul_left _ _ hb0]

/-! ### Suite 3: MAE Nonnegativity, Exact-Forecast Zero & Convexity (`Eq. 4`) -/

theorem solution_mae_metric_and_convexity :
    (∀ {N : ℕ} (pred obs : Fin N → ℝ), 0 ≤ mae pred obs) ∧
    (∀ {N : ℕ} (obs : Fin N → ℝ), mae obs obs = 0) ∧
    (∀ {N : ℕ} (p1 p2 obs : Fin N → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      mae (fun i => t * p1 i + (1 - t) * p2 i) obs ≤ t * mae p1 obs + (1 - t) * mae p2 obs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N pred obs
    unfold mae
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  · intro N obs
    unfold mae
    simp
  · intro N p1 p2 obs t ht0 ht1
    unfold mae
    have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsum : ∑ i : Fin N, |t * p1 i + (1 - t) * p2 i - obs i| ≤
        t * ∑ i : Fin N, |p1 i - obs i| + (1 - t) * ∑ i : Fin N, |p2 i - obs i| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : t * p1 i + (1 - t) * p2 i - obs i = t * (p1 i - obs i) + (1 - t) * (p2 i - obs i) := by ring
      rw [heq]
      calc |t * (p1 i - obs i) + (1 - t) * (p2 i - obs i)|
          ≤ |t * (p1 i - obs i)| + |(1 - t) * (p2 i - obs i)| := abs_add_le _ _
        _ = t * |p1 i - obs i| + (1 - t) * |p2 i - obs i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg h1t]
    calc (1 / (N : ℝ)) * ∑ i : Fin N, |t * p1 i + (1 - t) * p2 i - obs i|
        ≤ (1 / (N : ℝ)) * (t * ∑ i : Fin N, |p1 i - obs i| + (1 - t) * ∑ i : Fin N, |p2 i - obs i|) :=
          mul_le_mul_of_nonneg_left hsum hN
      _ = t * ((1 / (N : ℝ)) * ∑ i : Fin N, |p1 i - obs i|) +
            (1 - t) * ((1 / (N : ℝ)) * ∑ i : Fin N, |p2 i - obs i|) := by ring

/-! ### Suite 4: Inverse-CI Weighted Error Score (`WES`) Enclosure & Uniform-CI Reduction to `MAE` (`Eqs. 5-7`) -/

theorem solution_wes_enclosure_and_uniform_ci_reduction :
    (∀ {N : ℕ} (w pred obs : Fin N → ℝ) (lo hi : ℝ),
      (∀ i, 0 ≤ w i) → 0 < ∑ i : Fin N, w i →
      (∀ i, lo ≤ |pred i - obs i| ∧ |pred i - obs i| ≤ hi) →
      lo ≤ wes w pred obs ∧ wes w pred obs ≤ hi) ∧
    (∀ {N : ℕ} (pred obs : Fin N → ℝ) (cWidth : ℝ), 0 < N → 0 < cWidth →
      wes (fun _ => invCIWidth cWidth 0) pred obs = mae pred obs) ∧
    (∀ acp ncp : ℝ, 0 ≤ acp → acp ≤ 1 → 0 ≤ ncp → ncp ≤ 1 →
      0 ≤ cpa acp ncp ∧ cpa acp ncp ≤ 1 ∧ (cpa acp ncp = 0 ↔ acp = ncp)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N w pred obs lo hi hw hsum hb
    unfold wes
    constructor
    · rw [le_div_iff₀ hsum, Finset.mul_sum]
      calc ∑ i : Fin N, lo * w i
          = ∑ i : Fin N, w i * lo := Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ ≤ ∑ i : Fin N, w i * |pred i - obs i| :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).1 (hw i)
    · rw [div_le_iff₀ hsum, Finset.mul_sum]
      calc ∑ i : Fin N, w i * |pred i - obs i|
          ≤ ∑ i : Fin N, w i * hi :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).2 (hw i)
        _ = ∑ i : Fin N, hi * w i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro N pred obs cWidth hN hc
    unfold wes mae invCIWidth
    simp only [sub_zero, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hc0 : cWidth ≠ 0 := ne_of_gt hc
    field_simp [hN0, hc0]
  · intro acp ncp ha0 ha1 hn0 hn1
    unfold cpa
    refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩, by rw [abs_eq_zero, sub_eq_zero]⟩

/-! ### Suite 5: Verbatim Published `mAUC` Upper-Limit Erratum (`tadpoleWhitePaper.tex`, `arXiv:1805.03909`) -/

theorem solution_verbatim_erratum_mauc_diagonal_overcount :
    -- Exact difference identity: printed mAUC exceeds corrected mAUC by `(2/(L(L-1))) * sum_{i=2}^L A(i, i)`
    (∀ (L : ℕ) (A : ℕ → ℕ → ℝ),
      mAUCPrinted L A - mAUCCorrected L A =
        (2 / ((L : ℝ) * ((L : ℝ) - 1))) * ∑ i ∈ Finset.Icc 2 L, A i i) ∧
    -- On TADPOLE's 3-class Alzheimer benchmark (CN/MCI/AD), perfect separation gives corrected `mAUC = 1`
    -- while printed formula yields `4/3 > 1` (with `A(i,i)=1/2`) and `5/3 > 1` (with `A(i,i)=1`)
    (mAUCCorrected 3 perfectADMatrix = 1 ∧
      mAUCPrinted 3 perfectADMatrix = 4 / 3 ∧
      (1 : ℝ) < mAUCPrinted 3 perfectADMatrix ∧
      mAUCPrinted 3 (fun _ _ => 1) = 5 / 3) ∧
    -- Corrected 3-class mAUC always lies in `[0, 1]` whenever pairwise AUCs lie in `[0, 1]`
    (∀ A : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      0 ≤ mAUCCorrected 3 A ∧ mAUCCorrected 3 A ≤ 1) := by
  have hdiff : ∀ (L : ℕ) (A : ℕ → ℕ → ℝ),
      mAUCPrinted L A - mAUCCorrected L A =
        (2 / ((L : ℝ) * ((L : ℝ) - 1))) * ∑ i ∈ Finset.Icc 2 L, A i i := by
    intro L A
    unfold mAUCPrinted mAUCCorrected
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := le_trans (by norm_num) (Finset.mem_Icc.mp hi).1
    have hsplit : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : i ∉ Finset.Icc 1 (i - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    ring
  refine ⟨hdiff, ?_, ?_⟩
  · have h53 : mAUCPrinted 3 (fun _ _ => 1) = 5 / 3 := by
      unfold mAUCPrinted; norm_num [Finset.sum_Icc_succ_top]
    refine ⟨nonvacuous.1, nonvacuous.2.1, by rw [nonvacuous.2.1]; norm_num, h53⟩
  · intro A hA
    unfold mAUCCorrected
    have h23 : Finset.Icc 2 3 = {2, 3} := by decide
    have h11 : Finset.Icc 1 (2 - 1) = {1} := by decide
    have h12 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    rw [h23, Finset.sum_pair (by decide), h11, Finset.sum_singleton, h12, Finset.sum_pair (by decide)]
    have h21 := hA 2 1
    have h31 := hA 3 1
    have h32 := hA 3 2
    constructor <;> norm_num <;> linarith

end

end BioProblems.TadpoleAlzheimerForecastMetrics
