import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# TADPOLE Challenge: Prediction of Longitudinal Evolution in Alzheimer Disease

Formalizes the complete longitudinal Alzheimer disease clinical forecasting evaluation metrics
from the TADPOLE Challenge white paper (`arXiv:1805.03909`, `tadpoleWhitePaper.tex`, Eqs. 1-7):
Mann-Whitney pairwise AUC `\hat{A}(c_i | c_j)`, Hand-Till multiclass `mAUC`, Balanced Classification
Accuracy `BCA_i`, Mean Absolute Error `MAE`, inverse-confidence-interval Weighted Error Score `WES`,
Coverage Probability Accuracy `CPA = |ACP - NCP|`, and the verbatim published `mAUC` inner-sum
upper-limit erratum (`sum_{j=1}^{i}` instead of `sum_{j=1}^{i-1}` in `tadpoleWhitePaper.tex`,
causing printed `mAUC` to exceed `1` on the 3-class CN/MCI/AD Alzheimer benchmark) for:

Razvan V. Marinescu, Neil P. Oxtoby, Alexandra L. Young, Esther E. Bron, Arthur W. Toga,
Michael W. Weiner, Frederik Barkhof, Nick C. Fox, Stefan Klein, and Daniel C. Alexander (2018),
*TADPOLE Challenge: Prediction of Longitudinal Evolution in Alzheimer's Disease*,
arXiv:1805.03909.
-/

namespace BioProblems.TadpoleAlzheimerForecastMetrics

noncomputable section

open Finset

/-! ### 1. Classification Metrics (`Eqs. 1-3`: Pairwise AUC, Hand-Till `mAUC`, `BCA`) -/

/-- Pairwise Mann-Whitney AUC `\hat{A}(c_i | c_j) = (S_i - n_i (n_i + 1) / 2) / (n_i n_j)` (`Eq. 1`). -/
def pairwiseAUC (Si ni nj : ℝ) : ℝ :=
  (Si - ni * (ni + 1) / 2) / (ni * nj)

/-- Symmetrized pairwise Hand-Till AUC `\hat{A}(c_i, c_j) = (\hat{A}(c_i|c_j) + \hat{A}(c_j|c_i)) / 2`. -/
def symPairAUC (a_ij a_ji : ℝ) : ℝ :=
  (a_ij + a_ji) / 2

/-- Corrected Hand-Till `mAUC` over strictly lower-triangular class pairs `j < i` (`L(L-1)/2` pairs). -/
def mAUCCorrected (L : ℕ) (A : ℕ → ℕ → ℝ) : ℝ :=
  (2 / ((L : ℝ) * ((L : ℝ) - 1))) *
    ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Icc 1 (i - 1), A i j

/-- Verbatim printed `tadpoleWhitePaper.tex` `mAUC` with erroneous upper bound `j <= i` (`(L-1)(L+2)/2` terms). -/
def mAUCPrinted (L : ℕ) (A : ℕ → ℕ → ℝ) : ℝ :=
  (2 / ((L : ℝ) * ((L : ℝ) - 1))) *
    ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Icc 1 i, A i j

/-- Balanced Classification Accuracy `BCA = 1/2 * (TP/(TP+FN) + TN/(TN+FP))` (`Eq. 3`). -/
def bca (tp fp tn fn : ℝ) : ℝ :=
  (1 / 2) * (tp / (tp + fn) + tn / (tn + fp))

/-! ### 2. Continuous Biomarker Forecast Metrics (`Eqs. 4-7`: `MAE`, `WES`, `CPA`) -/

/-- Mean Absolute Error `MAE = (1/N) * sum_i |M_tilde_i - M_i|` (`Eq. 4`). -/
def mae {N : ℕ} (pred obs : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, |pred i - obs i|

/-- Inverse confidence-interval width weight `C_tilde_i = (C_+ - C_-)^{-1}` (`Eq. 6`). -/
def invCIWidth (cPlus cMinus : ℝ) : ℝ :=
  (cPlus - cMinus)⁻¹

/-- Weighted Error Score `WES = (sum C_tilde_i |pred_i - obs_i|) / (sum C_tilde_i)` (`Eq. 5`). -/
def wes {N : ℕ} (w pred obs : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i * |pred i - obs i|) / (∑ i : Fin N, w i)

/-- Coverage Probability Accuracy `CPA = |ACP - NCP|` (`Eq. 7`). -/
def cpa (acp ncp : ℝ) : ℝ :=
  |acp - ncp|

/-- Perfect 3-class CN/MCI/AD pairwise AUC matrix (`1` off-diagonal, `1/2` on diagonal). -/
def perfectADMatrix (i j : ℕ) : ℝ :=
  if i = j then 1 / 2 else 1

theorem nonvacuous :
    mAUCCorrected 3 perfectADMatrix = 1 ∧
      mAUCPrinted 3 perfectADMatrix = 4 / 3 ∧
      bca 10 0 15 0 = 1 ∧
      cpa (1 / 2) (1 / 2) = 0 := by
  have h1 : mAUCCorrected 3 perfectADMatrix = 1 := by
    unfold mAUCCorrected perfectADMatrix
    norm_num [Finset.sum_Icc_succ_top]
  have h2 : mAUCPrinted 3 perfectADMatrix = 4 / 3 := by
    unfold mAUCPrinted perfectADMatrix
    norm_num [Finset.sum_Icc_succ_top]
  refine ⟨h1, h2, by unfold bca; norm_num, by unfold cpa; norm_num⟩

end

end BioProblems.TadpoleAlzheimerForecastMetrics
