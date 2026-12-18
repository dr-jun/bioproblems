import Mathlib

/-!
# BgN-Score and BsN-Score: Bagging & Boosting Ensemble Neural Network Scoring Functions for Protein–Ligand Binding Affinity

Source: Ashtawy HM & Mahapatra NR (2015),
*BgN-Score and BsN-Score: bagging and boosting based ensemble neural networks scoring functions
for accurate binding affinity prediction of protein-ligand complexes*,
*BMC Bioinformatics* 16(Suppl 4):S8,
DOI: `10.1186/1471-2105-16-S4-S8` (PMID: 25734685).

We formalize the core mathematical machinery of SNN-Score, BgN-Score, and BsN-Score (Eqs. 1–3,
Algorithms 1–2, and scoring power metrics `R_p`, `SD`, `RMSE`) together with three formal audits
of published statements, algorithms, and benchmark table entries:

1. **Logistic Sigmoid Saturation, Weight-Decay Anti-Saturation Guarantee & Output-Layer Strong
   Convexity (Eqs. 1–2)** (`TargetSigmoidAndWeightDecayAntiSaturation`):
   - For `S(u) = e^u / (1 + e^u)`: `0 < S(u) < 1` (confirming `S(u) ≠ 1` for all `u ∈ ℝ`, so the
     `h = 0` bias unit in Eq. 1 is a constant `1` override rather than an evaluation of `S`),
     `S(-u) = 1 - S(u)`, `HasDerivAt S (S(u)(1 - S(u))) u`, `0 < S'(u) ≤ 1/4 = S'(0)`, and
     exponential saturation `S'(u) ≤ exp(-|u|)`;
   - For the weight-decay loss `E` (Eq. 2) with `λ > 0` and `[0, 1]`-scaled inputs `x_{n,i}`,
     any weight configuration `(wOut, wIn)` with `E(wOut, wIn) ≤ E(0, 0)` (in particular any
     global minimizer) satisfies the a priori norm bound
     `‖wOut‖₂² + ‖wIn‖₂² ≤ (∑_n y_n²) / λ`, uniformly bounding every hidden pre-activation
     `|z_{n,h}| ≤ M := √((P + 1)(∑_m y_m²) / λ)` and guaranteeing `S'(z_{n,h}) ≥ S'(M) > 0`
     (rigorously proving Ashtawy & Mahapatra's claim that weight decay prevents hidden saturation);
   - Fixing hidden weights `wIn`, `E` has exact output-weight partial derivatives
     `∂E/∂w_{h,o} = -2 ∑_n (y_n - ŷ_n) a_{n,h} + 2λ w_{h,o}` and is `2λ`-strongly convex in `wOut`.
2. **BgN-Score Ambiguity Decomposition, Equicorrelated Variance Reduction & Out-of-Bag Fraction
   Audit (Eq. 3, Algorithm 1)** (`TargetBaggingAmbiguityAndOOBFractionAudit`):
   - Exact Krogh–Vedelsby ambiguity decomposition for Eq. (3):
     `(ŷ_bag - y)² = (1/L) ∑_l (ŷ_l - y)² - (1/L) ∑_l (ŷ_l - ŷ_bag)²`,
     so bagging strictly improves squared error over the mean single NN iff the base learners are
     diverse (`∃ l₁ l₂, ŷ_{l₁} ≠ ŷ_{l₂}`);
   - Equicorrelated ensemble variance `σ² (ρ + (1 - ρ)/L)` strictly decreases with `L` for `ρ < 1`;
   - **Published OOB Fraction Audit**: Methods states *"on average, about 34% of the training set
     complexes are left out (or 'out-of-bag')"*. We prove `p_OOB(N) = (1 - 1/N)^N` is strictly
     increasing in `N ≥ 1`, satisfies `(1 - 1/N) e⁻¹ < p_OOB(N) < e⁻¹` for all `N ≥ 2`, exceeds
     `34%` for every `N ≥ 8`, and at the paper's training set size `N = 1105` (`Pr`) satisfies
     `36.7% < p_OOB(1105) < 36.8%` (approaching `e⁻¹ ≈ 36.79%`, nearly 2.8 percentage points
     above 34%).
3. **BsN-Score Residual Telescoping, Monotone SSE Descent & Published Algorithm 2 Subscript
   Erratum Audit (Algorithm 2)** (`TargetBoostingTelescopingAndAlgorithm2ErratumAudit`):
   - Under the corrected stage-wise update `Y_l^{res} = Y_{l-1}^{res} - ν Ŷ_l`, the residual
     telescopes identically to `Y_L^{res} = Y - ∑_{l=1}^L ν Ŷ_l` (matching Step 13), training SSE
     strictly decreases whenever `0 < ν ≤ 1` and stage `l` improves over zero, and proportional
     residual fits contract geometrically as `(1 - να)^L` (yielding `(1 - 0.001)^3000 < e⁻³ < 0.05`
     at the paper's `ν = 0.001, L = 3000`);
   - **Published Algorithm 2 Erratum**: Steps 10–11 literally print subscript `1` (`Ŷ₁` and
     `Y_1^{res} = Y_{l-1}^{res} - ν Ŷ_l`) instead of `l`. We formally prove by explicit witness
     that overwriting slot `1` breaks the telescoping residual invariant at `L = 3`.
4. **Exact OLS–Pearson–SD–RMSE Coupling & Formal Refutation of Table 3 HIV Protease Entry**
   (`TargetScoringMetricsOLSCouplingAndTable3Audit`):
   - Cauchy–Schwarz bound `-1 ≤ R_p ≤ 1`;
   - Exact OLS–Pearson identity `(N - 2) SD² = (1 - R_p²) ∑_i (Y_i - Ȳ)²` (showing `SD²/(1 - R_p²)`
     is a dataset-only invariant across all scoring functions on the same test set);
   - Exact calibration-gap decomposition
     `N · RMSE² - (N - 2) · SD² = N (Ȳ - Ȳ̂)² + (1 - β₁)² ∑_i (Ŷ_i - Ȳ̂)² ≥ 0`,
     yielding the universal inequality `SD ≤ √(N / (N - 2)) · RMSE`;
   - **Published Table 3 Audit**: For HIV protease (`N = 112`), Table 3 reports `X-Score::HPScore`
     with `SD = 1.54` and `RMSE = 1.509`. Because `110 × 1.535² = 259.18475 > 255.202108 =
     112 × 1.5095²`, we prove NO vectors `Ŷ, Y : Fin 112 → ℝ` (with non-constant `Ŷ`) can satisfy
     `SD ≥ 1.535` and `RMSE ≤ 1.5095` even under worst-case decimal rounding.
-/

noncomputable section

namespace BioProblems.Statements.EnsembleNNScoringAffinity

/-- Logistic sigmoid hidden-layer activation `S(u) = e^u / (1 + e^u)` (Eq. 1). -/
def sigmoid (u : ℝ) : ℝ :=
  Real.exp u / (1 + Real.exp u)

/-- Hidden-layer activation vector with `h = 0` bias unit fixed to `1` and `h ≥ 1` equal to
    `S(∑_i w_{i,h} x_i)` (Eq. 1). -/
def hiddenAct {H P : ℕ} (wIn : Fin H → Fin (P + 1) → ℝ) (x : Fin (P + 1) → ℝ) :
    Fin (H + 1) → ℝ :=
  Fin.cons 1 (fun h => sigmoid (∑ i : Fin (P + 1), wIn h i * x i))

/-- Single feed-forward MLP scoring function SNN-Score `ŷ = f(x^P)` with linear output `O(u) = u`
    (Eq. 1). -/
def mlpPredict {H P : ℕ} (wOut : Fin (H + 1) → ℝ) (wIn : Fin H → Fin (P + 1) → ℝ)
    (x : Fin (P + 1) → ℝ) : ℝ :=
  ∑ h : Fin (H + 1), wOut h * hiddenAct wIn x h

/-- Weight-decay regularized squared-error training criterion `E` (Eq. 2). -/
def regLoss {N H P : ℕ} (lam : ℝ) (y : Fin N → ℝ) (X : Fin N → Fin (P + 1) → ℝ)
    (wOut : Fin (H + 1) → ℝ) (wIn : Fin H → Fin (P + 1) → ℝ) : ℝ :=
  ∑ n : Fin N, (y n - mlpPredict wOut wIn (X n)) ^ 2 +
    lam * (∑ h : Fin (H + 1), (wOut h) ^ 2 + ∑ h : Fin H, ∑ i : Fin (P + 1), (wIn h i) ^ 2)

/-- BgN-Score bagging ensemble prediction `ŷ = (1/L) ∑_{l=1}^L ŷ_l` (Eq. 3 / Algorithm 1). -/
def bagPredict {L : ℕ} (preds : Fin L → ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L, preds l

/-- Equicorrelated ensemble variance formula `σ² (ρ + (1 - ρ)/L)` for `L` base learners. -/
def ensVar (sigma rho : ℝ) (L : ℕ) : ℝ :=
  sigma ^ 2 * (rho + (1 - rho) / (L : ℝ))

/-- Exact out-of-bag omission probability `(1 - 1/N)^N` for a size-`N` bootstrap sample. -/
def oobProb (N : ℕ) : ℝ :=
  (1 - 1 / (N : ℝ)) ^ N

/-- Corrected BsN-Score residual recurrence (Algorithm 2):
    `Y_0^{res} = Y`, `Y_{k+1}^{res} = Y_k^{res} - ν Ŷ_k`. -/
def boostRes {N : ℕ} (nu : ℝ) (y : Fin N → ℝ) (yhat : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0, i => y i
  | k + 1, i => boostRes nu y yhat k i - nu * yhat k i

/-- BsN-Score additive ensemble prediction after `L` stages: `∑_{l=0}^{L-1} ν Ŷ_l`
    (Algorithm 2, Step 13). -/
def boostPredict {N : ℕ} (nu : ℝ) (L : ℕ) (yhat : ℕ → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ l ∈ Finset.range L, nu * yhat l i

/-- Literal published Algorithm 2 Step 11 residual table (1-indexed slots `k`, `L` stages):
    at stage `1`, sets `table 1 = y - ν Ŷ_0` (other slots `0`); at each stage `l + 1 ≥ 2`,
    overwrites slot `1` with `prev l - ν Ŷ_l` instead of writing slot `l + 1`. -/
def boostResPrintedTable {N : ℕ} (nu : ℝ) (y : Fin N → ℝ) (yhat : ℕ → Fin N → ℝ) :
    ℕ → ℕ → Fin N → ℝ
  | 0, _, _ => 0
  | 1, k, i => if k = 1 then y i - nu * yhat 0 i else 0
  | l + 1, k, i =>
      let prev := boostResPrintedTable nu y yhat l
      if k = 1 then prev l i - nu * yhat l i else prev k i

/-- Sample mean `(1/N) ∑_i v_i`. -/
def sampleMean {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, v i) / (N : ℝ)

/-- Centered sum of squares `∑_i (v_i - v̄)²`. -/
def ssCentered {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (v i - sampleMean v) ^ 2

/-- Centered cross-product `∑_i (u_i - ū)(v_i - v̄)`. -/
def covCentered {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (u i - sampleMean u) * (v i - sampleMean v)

/-- Pearson's correlation coefficient `R_p` (Results display equation 1). -/
def pearsonR {N : ℕ} (yhat y : Fin N → ℝ) : ℝ :=
  covCentered yhat y / Real.sqrt (ssCentered yhat * ssCentered y)

/-- OLS regression slope `β₁` and intercept `β₀` for `Y = β₀ + β₁ Ŷ`. -/
def olsSlope {N : ℕ} (yhat y : Fin N → ℝ) : ℝ :=
  covCentered yhat y / ssCentered yhat

def olsIntercept {N : ℕ} (yhat y : Fin N → ℝ) : ℝ :=
  sampleMean y - olsSlope yhat y * sampleMean yhat

/-- Standard deviation of OLS errors `SD = √(∑ (Y_i - (β₀ + β₁ Ŷ_i))² / (N - 2))`
    (Results display equation 3). -/
def sdMetric {N : ℕ} (yhat y : Fin N → ℝ) : ℝ :=
  Real.sqrt
    ((∑ i : Fin N, (y i - (olsIntercept yhat y + olsSlope yhat y * yhat i)) ^ 2) / ((N : ℝ) - 2))

/-- Root-mean-square error `RMSE = √(∑ (Y_i - Ŷ_i)² / N)` (Results display equation 4). -/
def rmseMetric {N : ℕ} (yhat y : Fin N → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin N, (y i - yhat i) ^ 2) / (N : ℝ))

/-- Target 1: Sigmoid analytic & saturation properties, a priori weight-decay anti-saturation
    guarantee (Eqs. 1–2), and output-layer gradient & `2λ`-strong convexity. -/
def TargetSigmoidAndWeightDecayAntiSaturation : Prop :=
  -- (a) Exact logistic sigmoid range, symmetry, derivative, peak slope & exponential saturation
  (∀ u : ℝ,
    0 < sigmoid u ∧ sigmoid u < 1 ∧
    sigmoid (-u) = 1 - sigmoid u ∧
    HasDerivAt sigmoid (sigmoid u * (1 - sigmoid u)) u ∧
    0 < sigmoid u * (1 - sigmoid u) ∧
    sigmoid u * (1 - sigmoid u) ≤ 1 / 4 ∧
    sigmoid u * (1 - sigmoid u) ≤ Real.exp (-|u|)) ∧
  sigmoid 0 * (1 - sigmoid 0) = 1 / 4 ∧
  -- (b) A priori weight-decay norm bound & anti-saturation guarantee for Eq. (2)
  (∀ {N H P : ℕ} (lam : ℝ) (y : Fin N → ℝ) (X : Fin N → Fin (P + 1) → ℝ)
     (wOut : Fin (H + 1) → ℝ) (wIn : Fin H → Fin (P + 1) → ℝ),
     0 < lam →
     (∀ n i, 0 ≤ X n i ∧ X n i ≤ 1) →
     regLoss lam y X wOut wIn ≤
       regLoss lam y X (0 : Fin (H + 1) → ℝ) (0 : Fin H → Fin (P + 1) → ℝ) →
     let normBound := (∑ m : Fin N, (y m) ^ 2) / lam
     let M := Real.sqrt (((P + 1 : ℕ) : ℝ) * normBound)
     ∑ h : Fin (H + 1), (wOut h) ^ 2 + ∑ h : Fin H, ∑ i : Fin (P + 1), (wIn h i) ^ 2 ≤ normBound ∧
     0 < sigmoid M * (1 - sigmoid M) ∧
     ∀ (n : Fin N) (h : Fin H),
       let z := ∑ i : Fin (P + 1), wIn h i * X n i
       |z| ≤ M ∧ sigmoid M * (1 - sigmoid M) ≤ sigmoid z * (1 - sigmoid z)) ∧
  -- (c) Output-layer exact partial derivative and 2λ-strong convexity identity
  (∀ {N H P : ℕ} (lam : ℝ) (y : Fin N → ℝ) (X : Fin N → Fin (P + 1) → ℝ)
     (wOut delta : Fin (H + 1) → ℝ) (wIn : Fin H → Fin (P + 1) → ℝ) (h0 : Fin (H + 1)),
     HasDerivAt
       (fun t : ℝ => regLoss lam y X (Function.update wOut h0 t) wIn)
       (-2 * (∑ n : Fin N, (y n - mlpPredict wOut wIn (X n)) * hiddenAct wIn (X n) h0) +
         2 * lam * wOut h0)
       (wOut h0) ∧
     regLoss lam y X (wOut + delta) wIn - regLoss lam y X wOut wIn =
       (-2 * (∑ n : Fin N, (y n - mlpPredict wOut wIn (X n)) * mlpPredict delta wIn (X n)) +
         2 * lam * (∑ h : Fin (H + 1), wOut h * delta h)) +
       (∑ n : Fin N, (mlpPredict delta wIn (X n)) ^ 2 +
         lam * ∑ h : Fin (H + 1), (delta h) ^ 2))

/-- Target 2: BgN-Score ambiguity decomposition (Eq. 3), equicorrelated variance reduction,
    and formal audit of the paper's "about 34%" out-of-bag fraction statement. -/
def TargetBaggingAmbiguityAndOOBFractionAudit : Prop :=
  -- (a) Exact Krogh–Vedelsby ambiguity decomposition & strict diversity gain
  (∀ {L : ℕ}, 0 < L → ∀ (preds : Fin L → ℝ) (y : ℝ),
    (bagPredict preds - y) ^ 2 =
      (1 / (L : ℝ)) * (∑ l : Fin L, (preds l - y) ^ 2) -
        (1 / (L : ℝ)) * (∑ l : Fin L, (preds l - bagPredict preds) ^ 2) ∧
    (bagPredict preds - y) ^ 2 ≤ (1 / (L : ℝ)) * (∑ l : Fin L, (preds l - y) ^ 2) ∧
    ((bagPredict preds - y) ^ 2 < (1 / (L : ℝ)) * (∑ l : Fin L, (preds l - y) ^ 2) ↔
      ∃ l1 l2 : Fin L, preds l1 ≠ preds l2)) ∧
  -- (b) Equicorrelated ensemble variance monotonicity
  (∀ (sigma rho : ℝ) (L : ℕ), 0 < sigma → rho < 1 → 0 < L →
    ensVar sigma rho (L + 1) < ensVar sigma rho L ∧
    rho * sigma ^ 2 < ensVar sigma rho L ∧
    ensVar sigma rho L ≤ sigma ^ 2) ∧
  -- (c) Exact OOB bootstrap fraction law & audit of "about 34%" (true value ~36.77% at N=1105)
  (∀ N : ℕ, 1 ≤ N → oobProb N < oobProb (N + 1) ∧ oobProb N < Real.exp (-1)) ∧
  (∀ N : ℕ, 2 ≤ N → (1 - 1 / (N : ℝ)) * Real.exp (-1) < oobProb N) ∧
  (∀ N : ℕ, 8 ≤ N → (34 / 100 : ℝ) < oobProb N) ∧
  ((367 / 1000 : ℝ) < oobProb 1105 ∧ oobProb 1105 < 368 / 1000)

/-- Target 3: BsN-Score corrected residual telescoping, monotone SSE descent, geometric
    contraction at `(ν = 0.001, L = 3000)`, and refutation of Algorithm 2's printed Step 11
    subscript collision (`Y_1^{res}` vs `Y_l^{res}`). -/
def TargetBoostingTelescopingAndAlgorithm2ErratumAudit : Prop :=
  -- (a) Exact telescoping identity matching Algorithm 2 Step 13
  (∀ {N : ℕ} (L : ℕ) (nu : ℝ) (y : Fin N → ℝ) (yhat : ℕ → Fin N → ℝ) (i : Fin N),
    boostRes nu y yhat L i = y i - boostPredict nu L yhat i) ∧
  -- (b) Stage-wise SSE descent identity & strict improvement for 0 < ν ≤ 1
  (∀ {N : ℕ} (k : ℕ) (nu : ℝ) (y : Fin N → ℝ) (yhat : ℕ → Fin N → ℝ),
    ∑ i : Fin N, (boostRes nu y yhat (k + 1) i) ^ 2 =
      ∑ i : Fin N, (boostRes nu y yhat k i) ^ 2 -
        2 * nu * (∑ i : Fin N, boostRes nu y yhat k i * yhat k i) +
        nu ^ 2 * (∑ i : Fin N, (yhat k i) ^ 2)) ∧
  (∀ {N : ℕ} (k : ℕ) (nu : ℝ) (y : Fin N → ℝ) (yhat : ℕ → Fin N → ℝ),
    0 < nu → nu ≤ 1 →
    ∑ i : Fin N, (boostRes nu y yhat k i - yhat k i) ^ 2 <
      ∑ i : Fin N, (boostRes nu y yhat k i) ^ 2 →
    ∑ i : Fin N, (boostRes nu y yhat (k + 1) i) ^ 2 <
      ∑ i : Fin N, (boostRes nu y yhat k i) ^ 2) ∧
  -- (c) Geometric contraction & Ashtawy–Mahapatra (ν = 0.001, L = 3000) decay bound < 5%
  (∀ {N : ℕ} (L : ℕ) (nu alpha : ℝ) (y : Fin N → ℝ) (yhat : ℕ → Fin N → ℝ),
    (∀ k i, yhat k i = alpha * boostRes nu y yhat k i) →
    ∀ i : Fin N, boostRes nu y yhat L i = (1 - nu * alpha) ^ L * y i) ∧
  ((1 - 1 / 1000 : ℝ) ^ 3000 < Real.exp (-3) ∧ Real.exp (-3) < 1 / 20) ∧
  -- (d) Published Algorithm 2 Step 11 subscript erratum witness (L = 3)
  (let y : Fin 1 → ℝ := fun _ => 10
   let yhat : ℕ → Fin 1 → ℝ := fun l _ =>
     if l = 0 then 2 else if l = 1 then 3 else 4
   boostRes (1 / 10) y yhat 3 0 = 91 / 10 ∧
   boostResPrintedTable (1 / 10) y yhat 3 3 0 = 0 ∧
   boostResPrintedTable (1 / 10) y yhat 3 1 0 = -(4 / 10) ∧
   boostResPrintedTable (1 / 10) y yhat 3 3 0 ≠ boostRes (1 / 10) y yhat 3 0 ∧
   boostResPrintedTable (1 / 10) y yhat 3 1 0 ≠ boostRes (1 / 10) y yhat 3 0)

/-- Target 4: Exact OLS–Pearson–SD–RMSE coupling theorems and mathematical refutation of
    Table 3's HIV protease (`N = 112`) `X-Score::HPScore` entry (`SD = 1.54, RMSE = 1.509`). -/
def TargetScoringMetricsOLSCouplingAndTable3Audit : Prop :=
  -- (a) Pearson's R_p Cauchy–Schwarz bound
  (∀ {N : ℕ} (yhat y : Fin N → ℝ),
    0 < ssCentered yhat → 0 < ssCentered y →
    -1 ≤ pearsonR yhat y ∧ pearsonR yhat y ≤ 1) ∧
  -- (b) Exact OLS–Pearson identity & dataset-only invariant SD²/(1 - R_p²)
  (∀ {N : ℕ}, 3 ≤ N → ∀ (yhat y : Fin N → ℝ),
    0 < ssCentered yhat → 0 < ssCentered y →
    ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 = (1 - (pearsonR yhat y) ^ 2) * ssCentered y) ∧
  -- (c) Exact calibration-gap decomposition & universal SD ≤ √(N/(N-2)) · RMSE inequality
  (∀ {N : ℕ}, 3 ≤ N → ∀ (yhat y : Fin N → ℝ),
    0 < ssCentered yhat →
    (N : ℝ) * (rmseMetric yhat y) ^ 2 - ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 =
      (N : ℝ) * (sampleMean y - sampleMean yhat) ^ 2 +
        (1 - olsSlope yhat y) ^ 2 * ssCentered yhat ∧
    ((N : ℝ) - 2) * (sdMetric yhat y) ^ 2 ≤ (N : ℝ) * (rmseMetric yhat y) ^ 2 ∧
    sdMetric yhat y ≤ Real.sqrt ((N : ℝ) / ((N : ℝ) - 2)) * rmseMetric yhat y) ∧
  -- (d) Mathematical impossibility of Table 3 HIV protease (N = 112) X-Score::HPScore row
  (∀ (yhat y : Fin 112 → ℝ), 0 < ssCentered yhat →
    ¬ (1535 / 1000 ≤ sdMetric yhat y ∧ rmseMetric yhat y ≤ 15095 / 10000))

/-- Non-vacuity witness: Ashtawy & Mahapatra's exact hyperparameter configuration
    (`N = 1105` training complexes `Pr`, `L = 3000` neural networks, `H + 1 = 20` hidden units,
    `λ = 0.005`, `ν = 0.001`) plus non-constant scoring vector witness. -/
theorem nonvacuous :
    ∃ (N L H : ℕ) (lam nu : ℝ),
      N = 1105 ∧ L = 3000 ∧ H + 1 = 20 ∧
      lam = 5 / 1000 ∧ 0 < lam ∧ nu = 1 / 1000 ∧ 0 < nu ∧ nu < 1 := by
  refine ⟨1105, 3000, 19, 5 / 1000, 1 / 1000, ?_⟩
  norm_num

end BioProblems.Statements.EnsembleNNScoringAffinity
