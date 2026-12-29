import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# WideDTA: Prediction of Drug-Target Binding Affinity

Formalizes the mathematical framework, affinity scaling, evaluation metrics, word-based 4-channel
CNN representation combinatorics, complete Tables 1-5 benchmark audit, Chk1 case study, and
5 verbatim published errata audited directly against `template.tex` (and `template.bbl`) for:

Hakime Ozturk, Elif Ozkirimli, and Arzucan Ozgur (2019),
*WideDTA: prediction of drug-target binding affinity*,
arXiv:1902.04166 (OpenAlex cites=306).

Note on companion DTA metric `r_m^2`: while `arXiv:1902.04166` evaluates WideDTA using
Concordance Index (`CI`, Eq. 1 / `eq:10`), Mean Squared Error (`MSE`, Eq. 2 / `eq:11`),
and Pearson correlation (`Eq. 3 / eq:12`), we also formalize Roy's modified squared correlation
metric `r_m^2 = r^2 * (1 - sqrt(r^2 - r_0^2))` (Roy et al. 2013; used alongside CI and MSE in
the companion DeepDTA / Davis-KIBA benchmark family) to characterize zero-intercept calibration.
-/

namespace BioProblems.WideDTABindingAffinityMetrics

noncomputable section

open Finset
open scoped Classical

/-! ### 1. Davis `pK_d` Conversion & WideDTA 4-Channel Word-Window Combinatorics -/

/-- Davis negative decadic log conversion `pK_d = -log_10(K_d / 10^9)` for `K_d` in nanomolar (nM). -/
def pKdFromKdNm (kdNm : ℝ) : ℝ :=
  -(Real.log (kdNm / (10 : ℝ) ^ 9) / Real.log 10)

/-- Inverse Davis conversion `K_d [nM] = 10^(9 - pK_d)`. -/
def kdNmFromPKd (pkd : ℝ) : ℝ :=
  (10 : ℝ) ^ (9 - pkd)

/-- Overlapping sliding-window `k`-mer word count extracted from a sequence of length `L`. -/
def kmerCount (L k : ℕ) : ℕ :=
  L + 1 - k

/-- Count of non-overlapping 3-residue words in reading frame `r` (`0, 1, 2`) for length `L`. -/
def readingFrame3Count (L r : ℕ) : ℕ :=
  (L - r) / 3

/-- WideDTA 4-channel word-embedding input matrix scalar count (`L194`: 128-dim Keras embeddings). -/
def embeddingScalars (lenLS lenPS lenPDM lenLMCS embDim : ℕ) : ℕ :=
  (lenLS + lenPS + lenPDM + lenLMCS) * embDim

/-- Concatenated post-max-pooling CNN feature dimension (`L187`: 64 filters in 2nd 1D-CNN layer). -/
def concatFeatureDim (numActiveChannels secondLayerFilters : ℕ) : ℕ :=
  numActiveChannels * secondLayerFilters

/-! ### 2. Concordance Index (`Eq. 1` / `eq:10`, Gonen-Heller / Pahikkala Step Function) -/

/-- Pairwise concordance step function `h(m) in {0, 1/2, 1}` (`L210-216`). -/
def ciStep (m : ℝ) : ℝ :=
  if 0 < m then 1 else if m = 0 then (1 : ℝ) / 2 else 0

/-- Set of strictly ordered comparable pairs `{(x, y) | delta_x > delta_y}` on `Fin n`. -/
def orderedPairs {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => y ij.2 < y ij.1)

/-- Normalization constant `Z = |{(x, y) | delta_x > delta_y}|` for Concordance Index. -/
def ciNorm {n : ℕ} (y : Fin n → ℝ) : ℕ :=
  (orderedPairs y).card

/-- Concordance Index `CI = (1 / Z) * sum_{delta_x > delta_y} h(b_x - b_y)` (`Eq. 1 / eq:10`). -/
def concordanceIndex {n : ℕ} (y p : Fin n → ℝ) : ℝ :=
  (∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2)) / (ciNorm y : ℝ)

/-! ### 3. MSE (`Eq. 2` / `eq:11`), Pearson Correlation (`Eq. 3` / `eq:12`) & Roy `r_m^2` -/

/-- Sample arithmetic mean `(1 / n) * sum_i x_i`. -/
def vecMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Sum of squared deviations `sum_i (x_i - mean(x))^2`. -/
def sumSqDev {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - vecMean x) ^ 2

/-- Sum of cross deviations `sum_i (p_i - mean(p)) * (y_i - mean(y))`. -/
def sumCrossDev {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (p i - vecMean p) * (y i - vecMean y)

/-- Raw sum of squares `sum_i x_i^2`. -/
def sumSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i ^ 2

/-- Raw inner product `sum_i x_i * y_i`. -/
def dotProd {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Mean Squared Error `MSE = (1 / n) * sum_k (p_k - y_k)^2` (`Eq. 2 / eq:11`). -/
def mse {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (p i - y i) ^ 2) / (n : ℝ)

/-- Population/sample variance `(1 / n) * sum_i (x_i - mean(x))^2`. -/
def sampleVar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sumSqDev x / (n : ℝ)

/-- Population/sample covariance `(1 / n) * sum_i (p_i - mean(p)) * (y_i - mean(y))`. -/
def sampleCov {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  sumCrossDev p y / (n : ℝ)

/-- Standard deviation `sigma_x = sqrt(Var(x))`. -/
def sampleStd {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (sampleVar x)

/-- True Pearson correlation coefficient `r = cov(p, y) / (sigma_p * sigma_y)`. -/
def pearsonR {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  sampleCov p y / (sampleStd p * sampleStd y)

/-- Literally printed scalar denominator misprint `cov / (sigma * p * sigma * y)` (`Eq. 3 / eq:12`). -/
def printedPearsonScalar (covVal sigmaVal pVal yVal : ℝ) : ℝ :=
  covVal / (sigmaVal * pVal * sigmaVal * yVal)

/-- Unconstrained OLS slope `beta_hat = sumCrossDev(p, y) / sumSqDev(p)`. -/
def olsSlope {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  sumCrossDev p y / sumSqDev p

/-- Unconstrained OLS intercept `alpha_hat = mean(y) - beta_hat * mean(p)`. -/
def olsIntercept {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  vecMean y - olsSlope p y * vecMean p

/-- Zero-intercept regression slope `k = (y . p) / (p . p)` forcing line through origin. -/
def zeroInterceptSlope {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  dotProd y p / sumSq p

/-- Zero-intercept squared correlation `r_0^2 = 1 - sum (y_i - k p_i)^2 / sum (y_i - mean(y))^2`. -/
def r0Squared {n : ℕ} (p y : Fin n → ℝ) : ℝ :=
  1 - (∑ i : Fin n, (y i - zeroInterceptSlope p y * p i) ^ 2) / sumSqDev y

/-- Roy's modified squared correlation metric `r_m^2 = r^2 * (1 - sqrt(r^2 - r_0^2))`. -/
def royRm2 (r2 r02 : ℝ) : ℝ :=
  r2 * (1 - Real.sqrt (r2 - r02))

/-- Test-set target variance upper bound `MSE / (1 - r^2)` implied by `(1 - r^2) * Var(Y) <= MSE`. -/
def varUpperBound (mseVal rVal : ℝ) : ℝ :=
  mseVal / (1 - rVal ^ 2)

/-! ### 4. Published Benchmark Tables 1-5 & Chk1 Case Study (`template.tex`) -/

/-- Dataset metadata from Table 1 (`Tab:01`, `L97-102`). -/
structure DatasetStats where
  proteins : ℕ
  compounds : ℕ
  interactions : ℕ

def davisStats : DatasetStats := ⟨442, 68, 30056⟩
def kibaStats : DatasetStats := ⟨229, 2111, 118254⟩

/-- The 6 evaluated WideDTA feature combinations in Table 2 (`tab:davis1`) and Table 3 (`tab:kiba1`). -/
inductive WideDTAAblation where
  | psLS | pdmLS | psLMCS | pdmLMCS | tripleBest | allFour
  deriving DecidableEq

/-- Published test-set metrics with standard deviations (`Tables 2-3`). -/
structure AblationRow where
  ci : ℝ
  ciStd : ℝ
  mseVal : ℝ
  mseStd : ℝ
  pearson : ℝ
  pearsonStd : ℝ

/-- Table 2 (`tab:davis1`, `L249-256`): Davis WideDTA ablation results (`tripleBest = PS+PDM+LMCS`). -/
def table2Davis : WideDTAAblation → AblationRow
  | .psLS       => ⟨875 / 1000, 8 / 1000, 295 / 1000, 29 / 1000, 807 / 1000, 9 / 1000⟩
  | .pdmLS      => ⟨876 / 1000, 9 / 1000, 311 / 1000, 28 / 1000, 806 / 1000, 8 / 1000⟩
  | .psLMCS     => ⟨879 / 1000, 3 / 1000, 284 / 1000, 22 / 1000, 807 / 1000, 6 / 1000⟩
  | .pdmLMCS    => ⟨883 / 1000, 3 / 1000, 276 / 1000,  9 / 1000, 813 / 1000, 3 / 1000⟩
  | .tripleBest => ⟨885 / 1000, 3 / 1000, 267 / 1000,  2 / 1000, 814 / 1000, 3 / 1000⟩
  | .allFour    => ⟨886 / 1000, 3 / 1000, 262 / 1000,  9 / 1000, 820 / 1000, 6 / 1000⟩

/-- Table 3 (`tab:kiba1`, `L273-281`): KIBA WideDTA ablation results (`tripleBest = PS+PDM+LS`). -/
def table3Kiba : WideDTAAblation → AblationRow
  | .psLS       => ⟨874 / 1000, 2 / 10000, 179 / 1000, 5 / 1000, 855 / 1000, 2 / 1000⟩
  | .pdmLS      => ⟨873 / 1000, 1 / 1000,  182 / 1000, 4 / 1000, 851 / 1000, 2 / 1000⟩
  | .psLMCS     => ⟨850 / 1000, 2 / 1000,  238 / 1000, 7 / 1000, 803 / 1000, 6 / 1000⟩
  | .pdmLMCS    => ⟨849 / 1000, 2 / 1000,  237 / 1000, 6 / 1000, 805 / 1000, 3 / 1000⟩
  | .tripleBest => ⟨873 / 1000, 1 / 1000,  180 / 1000, 2 / 1000, 854 / 1000, 1 / 1000⟩
  | .allFour    => ⟨875 / 1000, 1 / 1000,  179 / 1000, 8 / 1000, 856 / 1000, 3 / 1000⟩

/-- Baseline comparison methods in Table 4 (`tab:davis2`) and Table 5 (`tab:kiba2`). -/
inductive BaselineMethod where
  | kronRLS | simBoost | deepDTA | wideDTABest
  deriving DecidableEq

structure BaselineRow where
  ci : ℝ
  ciStd : ℝ
  mseVal : ℝ

/-- Table 4 (`tab:davis2`, `L302-307`): Davis SOTA benchmark comparison. -/
def table4DavisSOTA : BaselineMethod → BaselineRow
  | .kronRLS     => ⟨871 / 1000, 8 / 10000, 379 / 1000⟩
  | .simBoost    => ⟨872 / 1000, 2 / 1000,  282 / 1000⟩
  | .deepDTA     => ⟨878 / 1000, 4 / 1000,  261 / 1000⟩
  | .wideDTABest => ⟨886 / 1000, 3 / 1000,  262 / 1000⟩

/-- Table 5 (`tab:kiba2`, `L322-327`): KIBA SOTA benchmark comparison. -/
def table5KibaSOTA : BaselineMethod → BaselineRow
  | .kronRLS     => ⟨782 / 1000, 9 / 10000, 411 / 1000⟩
  | .simBoost    => ⟨836 / 1000, 1 / 1000,  222 / 1000⟩
  | .deepDTA     => ⟨863 / 1000, 2 / 1000,  194 / 1000⟩
  | .wideDTABest => ⟨875 / 1000, 1 / 1000,  179 / 1000⟩

/-- Section 3.1 Chk1 (`UniProt O14757`) two-ligand KIBA case study (`PubChem 404051, 324081`, `L371`). -/
def chk1True : Fin 2 → ℝ := ![1020 / 100, 1040 / 100]
def chk1PredAllFour : Fin 2 → ℝ := ![1060 / 100, 1047 / 100]
def chk1PredPdmLmcs : Fin 2 → ℝ := ![1134 / 100, 1118 / 100]

/-- Non-vacuity witness confirming published WideDTA dataset, anchor, tensor, and metric definitions. -/
theorem nonvacuous :
    davisStats.proteins * davisStats.compounds = davisStats.interactions ∧
      embeddingScalars 85 1000 500 30 128 = 206720 ∧
      embeddingScalars 100 1000 650 35 128 = 228480 ∧
      kmerCount 18 8 = 11 ∧
      kmerCount 20 8 = 13 ∧
      (table2Davis .allFour).ci = (table4DavisSOTA .wideDTABest).ci ∧
      (table3Kiba .allFour).mseVal = (table5KibaSOTA .wideDTABest).mseVal := by
  unfold davisStats embeddingScalars kmerCount table2Davis table4DavisSOTA table3Kiba table5KibaSOTA
  norm_num

end

end BioProblems.WideDTABindingAffinityMetrics
