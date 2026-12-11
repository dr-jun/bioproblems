import Mathlib

/-!
# DCE-MRI Patlak Blood-Brain Barrier Permeability & CSF sPDGFRβ Biomarker Separation

Source: Nation DA, Sweeney MD, Montagne A, Sagare AP, D'Orazio LM, Pachicano M, Sepehrband F,
Nelson AR, Buennagel DP, Harrington MG, Benzinger TLS, Fagan AM, Ringman JM, Schneider LS,
Morris JC, Chui HC, Law M, Toga AW, Zlokovic BV (2019),
*Blood-brain barrier breakdown is an early biomarker of human cognitive dysfunction*,
Nature Medicine 25:270–276 (`PMC6367058`, DOI `10.1038/s41591-018-0297-y`).

We formalize the core mathematical equations and statistical biomarker framework from Online Methods
(*Quantification of the Subtle Blood-Brain Barrier Permeability* and *Statistical Analyses*):
1. **Patlak Graphical Linearization & Exact Slope/Intercept Identifiability**:
   From the unidirectional DCE-MRI Patlak integral equation (Online Methods; Patlak & Blasberg 1985),
   `C_tissue(t) = K_trans * ∫₀ᵗ C_AIF(u) du + v_p * C_AIF(t)`,
   dividing by arterial blood concentration `C_AIF(t)` yields the exact affine Patlak plot
   `Y(t) = K_trans * θ(t) + v_p`, with `θ(t) = (∫₀ᵗ C_AIF(u) du) / C_AIF(t)`.
   We prove exact two-point and multi-point ordinary least-squares (OLS) recovery of `(K_trans, v_p)`,
   together with the exact closed-form integral, super-linear stretch-time dilation `θ'(t) > 1`
   (`θ(t₂) - θ(t₁) > t₂ - t₁`), and automatic OLS identifiability for the paper's bi-exponential
   internal-carotid arterial input function (AIF).
2. **Positivity, Unidirectional Monotonicity & Asymptotic Retention of `K_trans` Leakage**:
   For any continuous positive arterial bolus `C_AIF`, we prove exact equivalence between intact BBB
   (`K_trans = 0`) vs. BBB breakdown (`K_trans > 0`) and extravascular contrast accumulation,
   strict monotonicity of tissue contrast and Patlak ratio in `K_trans`, equal-`v_p` inter-subject
   ordinate separation, exact instantaneous influx rate `d/dt C_EES(t) = K_trans * C_AIF(t)`, strict
   temporal monotonicity over acquisition time, and asymptotic saturation `C_tissue(t) → K_trans * AUC_∞`
   for bi-exponential AIFs.
3. **Hierarchical Logistic Regression & Odds-Ratio Biomarker Separation (CSF sPDGFRβ & `K_trans`)**:
   Modeling the paper's block-1 (CSF Aβ₁₋₄₂, pTau, HC/PHC volume, demographics, APOE-ε4) / block-2
   (CSF sPDGFRβ or regional hippocampal `K_trans`) hierarchical logistic regression (Online Methods,
   Statistical Analyses; Supplementary Tables 3–10), we prove exact covariate-invariance of the
   adjusted odds ratio `OR = exp(β (x₂ - x₁))` across all Aβ/pTau/volume strata, strict risk
   separation for `β > 0`, exact marginal sensitivity `β p (1 - p)` peaking uniquely at `β / 4` on
   the decision boundary `p = 1/2`, exact risk-threshold biomarker cutoffs, and exact power-law odds
   ratios `(s₂ / s₁)^(β / ln 10)` under the paper's `log₁₀`-normalization of skewed CSF biomarkers.
-/

namespace BioProblems.Statements.PatlakBBBPermeability

open MeasureTheory Filter Topology

/-- Bi-exponential arterial input function (AIF) fitted to the internal carotid artery ROI prior to
Patlak linearized regression (Nation et al. 2019, Online Methods, Quantification of the Subtle
Blood-Brain Barrier Permeability). -/
structure BiExpAIF where
  A1 : ℝ
  A2 : ℝ
  alpha1 : ℝ
  alpha2 : ℝ
  hA1 : 0 < A1
  hA2 : 0 < A2
  halpha1 : 0 < alpha1
  halpha2 : 0 < alpha2

/-- Bi-exponential arterial contrast concentration `C_AIF(t) = A₁ e^{-α₁ t} + A₂ e^{-α₂ t}`. -/
noncomputable def biExpConc (p : BiExpAIF) (t : ℝ) : ℝ :=
  p.A1 * Real.exp (-(p.alpha1 * t)) + p.A2 * Real.exp (-(p.alpha2 * t))

/-- Exact time derivative of the bi-exponential arterial input function:
`C_AIF'(t) = -A₁ α₁ e^{-α₁ t} - A₂ α₂ e^{-α₂ t}`. -/
noncomputable def biExpDeriv (p : BiExpAIF) (t : ℝ) : ℝ :=
  -(p.A1 * p.alpha1 * Real.exp (-(p.alpha1 * t))) -
    p.A2 * p.alpha2 * Real.exp (-(p.alpha2 * t))

/-- Exact closed-form cumulative arterial exposure `∫₀ᵗ C_AIF(u) du` for a bi-exponential AIF. -/
noncomputable def biExpIntegralClosed (p : BiExpAIF) (t : ℝ) : ℝ :=
  (p.A1 / p.alpha1) * (1 - Real.exp (-(p.alpha1 * t))) +
    (p.A2 / p.alpha2) * (1 - Real.exp (-(p.alpha2 * t)))

/-- Asymptotic total arterial exposure (AUC₀^∞) of a bi-exponential AIF: `A₁/α₁ + A₂/α₂`. -/
noncomputable def biExpTotalAUC (p : BiExpAIF) : ℝ :=
  p.A1 / p.alpha1 + p.A2 / p.alpha2

/-- Cumulative arterial contrast exposure `∫₀ᵗ C_AIF(u) du` from bolus arrival `0` to time `t`. -/
noncomputable def aifIntegral (C_AIF : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, C_AIF u

/-- Extravascular extracellular space (EES) contrast leakage `K_trans ∫₀ᵗ C_AIF(u) du` under
unidirectional blood-to-brain transfer (Online Methods, Patlak equation). -/
noncomputable def extravascularLeakage (K_trans : ℝ) (C_AIF : ℝ → ℝ) (t : ℝ) : ℝ :=
  K_trans * aifIntegral C_AIF t

/-- Total tissue gadolinium concentration in the Patlak unidirectional BBB permeability model:
`C_tissue(t) = K_trans ∫₀ᵗ C_AIF(u) du + v_p C_AIF(t)`
(Nation et al. 2019, Online Methods, Quantification of the Subtle Blood-Brain Barrier Permeability). -/
noncomputable def tissueConc (K_trans v_p : ℝ) (C_AIF : ℝ → ℝ) (t : ℝ) : ℝ :=
  extravascularLeakage K_trans C_AIF t + v_p * C_AIF t

/-- Patlak graphical stretch-time (abscissa) `θ(t) = (∫₀ᵗ C_AIF(u) du) / C_AIF(t)`. -/
noncomputable def patlakTime (C_AIF : ℝ → ℝ) (t : ℝ) : ℝ :=
  aifIntegral C_AIF t / C_AIF t

/-- Patlak graphical normalized tissue-to-blood concentration ratio (ordinate)
`Y(t) = C_tissue(t) / C_AIF(t)`. -/
noncomputable def patlakRatio (K_trans v_p : ℝ) (C_AIF : ℝ → ℝ) (t : ℝ) : ℝ :=
  tissueConc K_trans v_p C_AIF t / C_AIF t

/-- Sample mean of a real observable `f` across a finite set of DCE-MRI acquisition times `s`. -/
noncomputable def sampleMean (s : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ t ∈ s, f t) / (s.card : ℝ)

/-- Ordinary least-squares (OLS) Patlak graphical slope estimator `K̂_trans` over acquisition times `s`
(Online Methods, Patlak linearized regression mathematical analysis). -/
noncomputable def patlakOLSSlope (s : Finset ℝ) (θ Y : ℝ → ℝ) : ℝ :=
  let θBar := sampleMean s θ
  let YBar := sampleMean s Y
  (∑ t ∈ s, (θ t - θBar) * (Y t - YBar)) / (∑ t ∈ s, (θ t - θBar) ^ 2)

/-- Ordinary least-squares (OLS) Patlak graphical intercept estimator `v̂_p` over acquisition times `s`. -/
noncomputable def patlakOLSIntercept (s : Finset ℝ) (θ Y : ℝ → ℝ) : ℝ :=
  sampleMean s Y - patlakOLSSlope s θ Y * sampleMean s θ

/-- Standard logistic probability `σ(η) = 1 / (1 + exp(-η))` for binary cognitive impairment
classification (CDR 0.5 vs 0 or 1+ vs 0 domains impaired; Online Methods, Statistical Analyses). -/
noncomputable def logisticProb (eta : ℝ) : ℝ :=
  1 / (1 + Real.exp (-eta))

/-- Hierarchical block-2 logistic model probability with block-1 covariate linear predictor `eta_cov`
(CSF Aβ₁₋₄₂, pTau, PiB-PET, HC/PHC volume, demographics, APOE-ε4) and block-2 BBB biomarker `x`
(CSF sPDGFRβ or regional hippocampal `K_trans`) with log-odds coefficient `beta`. -/
noncomputable def hierLogitProb (eta_cov beta x : ℝ) : ℝ :=
  logisticProb (eta_cov + beta * x)

/-- Odds transformation `Odds(p) = p / (1 - p)`. -/
noncomputable def odds (p : ℝ) : ℝ :=
  p / (1 - p)

/-- Covariate-adjusted odds ratio comparing biomarker level `x2` against `x1` at fixed covariate
linear predictor `eta_cov`. -/
noncomputable def adjustedOR (eta_cov beta x1 x2 : ℝ) : ℝ :=
  odds (hierLogitProb eta_cov beta x2) / odds (hierLogitProb eta_cov beta x1)

/-- Base-10 logarithm `log₁₀(s) = ln(s) / ln(10)` applied for distribution normalization of skewed
CSF biomarker measures such as CSF sPDGFRβ (Online Methods, Statistical Analyses). -/
noncomputable def log10Biomarker (s : ℝ) : ℝ :=
  Real.log s / Real.log 10

/-- Target 1: Graphical Patlak linearization, two-point and multi-point OLS identifiability of
`(K_trans, v_p)`, and bi-exponential carotid AIF closed-form integration with super-linear
stretch-time dilation `θ'(t) > 1` guaranteeing non-degenerate regression abscissae. -/
def TargetPatlakLinearizationIdentifiability : Prop :=
  (∀ (K_trans v_p : ℝ) (C_AIF : ℝ → ℝ) (t : ℝ),
    C_AIF t ≠ 0 →
    patlakRatio K_trans v_p C_AIF t = K_trans * patlakTime C_AIF t + v_p) ∧
  (∀ (K_trans v_p : ℝ) (C_AIF : ℝ → ℝ) (t1 t2 : ℝ),
    C_AIF t1 ≠ 0 → C_AIF t2 ≠ 0 →
    patlakTime C_AIF t1 ≠ patlakTime C_AIF t2 →
    let θ := patlakTime C_AIF
    let Y := patlakRatio K_trans v_p C_AIF
    (Y t2 - Y t1) / (θ t2 - θ t1) = K_trans ∧
    (θ t2 * Y t1 - θ t1 * Y t2) / (θ t2 - θ t1) = v_p ∧
    (∀ (K' v' : ℝ),
      tissueConc K' v' C_AIF t1 = tissueConc K_trans v_p C_AIF t1 →
      tissueConc K' v' C_AIF t2 = tissueConc K_trans v_p C_AIF t2 →
      K' = K_trans ∧ v' = v_p)) ∧
  (∀ (K_trans v_p : ℝ) (C_AIF : ℝ → ℝ) (s : Finset ℝ),
    s.Nonempty →
    (∀ t ∈ s, C_AIF t ≠ 0) →
    0 < ∑ t ∈ s, (patlakTime C_AIF t - sampleMean s (patlakTime C_AIF)) ^ 2 →
    patlakOLSSlope s (patlakTime C_AIF) (patlakRatio K_trans v_p C_AIF) = K_trans ∧
    patlakOLSIntercept s (patlakTime C_AIF) (patlakRatio K_trans v_p C_AIF) = v_p) ∧
  (∀ (p : BiExpAIF),
    (∀ t : ℝ, aifIntegral (biExpConc p) t = biExpIntegralClosed p t) ∧
    (∀ t : ℝ,
      HasDerivAt (patlakTime (biExpConc p))
        (1 - patlakTime (biExpConc p) t * (biExpDeriv p t / biExpConc p t)) t) ∧
    (∀ t : ℝ, 0 < t →
      1 < 1 - patlakTime (biExpConc p) t * (biExpDeriv p t / biExpConc p t)) ∧
    (∀ t1 t2 : ℝ, 0 ≤ t1 → t1 < t2 →
      t2 - t1 < patlakTime (biExpConc p) t2 - patlakTime (biExpConc p) t1) ∧
    (∀ t : ℝ, 0 < t → t < patlakTime (biExpConc p) t) ∧
    (∀ (K_trans v_p : ℝ) (s : Finset ℝ) (t1 t2 : ℝ),
      t1 ∈ s → t2 ∈ s → 0 ≤ t1 → t1 < t2 →
      patlakOLSSlope s (patlakTime (biExpConc p)) (patlakRatio K_trans v_p (biExpConc p)) = K_trans ∧
      patlakOLSIntercept s (patlakTime (biExpConc p)) (patlakRatio K_trans v_p (biExpConc p)) = v_p))

/-- Target 2: Positivity, intact-vs-breakdown dichotomy, strict `K_trans` and temporal monotonicity,
equal-`v_p` inter-subject Patlak ordinate separation, instantaneous influx rate, and bi-exponential
asymptotic contrast saturation. -/
def TargetKTransLeakageMonotonicityPositivity : Prop :=
  (∀ (C_AIF : ℝ → ℝ),
    Continuous C_AIF →
    (∀ u : ℝ, 0 ≤ u → 0 < C_AIF u) →
    (∀ t : ℝ, 0 < t → 0 < aifIntegral C_AIF t) ∧
    (∀ (K_trans v_p t : ℝ), 0 < t →
      (0 ≤ K_trans ↔ v_p * C_AIF t ≤ tissueConc K_trans v_p C_AIF t) ∧
      (K_trans = 0 ↔ tissueConc K_trans v_p C_AIF t = v_p * C_AIF t) ∧
      (0 < K_trans ↔ v_p * C_AIF t < tissueConc K_trans v_p C_AIF t)) ∧
    (∀ (K1 K2 v_p t : ℝ), 0 < t →
      (K1 < K2 ↔ tissueConc K1 v_p C_AIF t < tissueConc K2 v_p C_AIF t) ∧
      (K1 < K2 ↔ patlakRatio K1 v_p C_AIF t < patlakRatio K2 v_p C_AIF t) ∧
      patlakRatio K2 v_p C_AIF t - patlakRatio K1 v_p C_AIF t =
        (K2 - K1) * patlakTime C_AIF t) ∧
    (∀ (K_trans t : ℝ),
      HasDerivAt (extravascularLeakage K_trans C_AIF) (K_trans * C_AIF t) t) ∧
    (∀ (K_trans t1 t2 : ℝ), 0 < K_trans → 0 ≤ t1 → t1 < t2 →
      extravascularLeakage K_trans C_AIF t1 < extravascularLeakage K_trans C_AIF t2)) ∧
  (∀ (p : BiExpAIF) (K_trans v_p : ℝ),
    0 < K_trans →
    (∀ t : ℝ, 0 ≤ t →
      0 ≤ extravascularLeakage K_trans (biExpConc p) t ∧
      extravascularLeakage K_trans (biExpConc p) t < K_trans * biExpTotalAUC p) ∧
    Tendsto (tissueConc K_trans v_p (biExpConc p)) atTop
      (nhds (K_trans * biExpTotalAUC p)))

/-- Target 3: Hierarchical logistic regression & odds-ratio biomarker separation (CSF sPDGFRβ and
regional hippocampal `K_trans`), proving exact covariate invariance of adjusted odds ratios across
Aβ/pTau/volume strata, peak boundary sensitivity `β / 4`, exact risk-threshold cutoffs, and exact
power-law odds ratios on the `log₁₀`-normalized CSF biomarker scale. -/
def TargetLogisticBiomarkerSeparation : Prop :=
  (∀ (eta : ℝ),
    0 < logisticProb eta ∧ logisticProb eta < 1 ∧
    odds (logisticProb eta) = Real.exp eta ∧
    Real.log (odds (logisticProb eta)) = eta) ∧
  (∀ (eta_cov beta x1 x2 : ℝ),
    adjustedOR eta_cov beta x1 x2 = Real.exp (beta * (x2 - x1)) ∧
    (0 < beta → x1 < x2 →
      1 < adjustedOR eta_cov beta x1 x2 ∧
      hierLogitProb eta_cov beta x1 < hierLogitProb eta_cov beta x2)) ∧
  (∀ (eta_cov beta x : ℝ),
    let p := hierLogitProb eta_cov beta x
    HasDerivAt (fun u => hierLogitProb eta_cov beta u) (beta * p * (1 - p)) x ∧
    (0 < beta →
      0 < beta * p * (1 - p) ∧
      beta * p * (1 - p) ≤ beta / 4 ∧
      (beta * p * (1 - p) = beta / 4 ↔ eta_cov + beta * x = 0))) ∧
  (∀ (eta_cov beta x tau : ℝ),
    0 < beta → 0 < tau → tau < 1 →
    (tau < hierLogitProb eta_cov beta x ↔
      (Real.log (tau / (1 - tau)) - eta_cov) / beta < x)) ∧
  (∀ (eta_cov beta s1 s2 : ℝ),
    0 < s1 → 0 < s2 →
    adjustedOR eta_cov beta (log10Biomarker s1) (log10Biomarker s2) =
      (s2 / s1) ^ (beta / Real.log 10)) ∧
  (∀ (eta_cov beta s : ℝ),
    0 < s →
    adjustedOR eta_cov beta (log10Biomarker s) (log10Biomarker (10 * s)) = Real.exp beta)

/-- Concrete physiological bi-exponential arterial input function witness (`A₁ = 2 mM`, `A₂ = 1 mM`,
`α₁ = 1 min⁻¹`, `α₂ = 1/10 min⁻¹`) consistent with 0.05 mmol/kg gadolinium bolus DCE-MRI over the
16-minute scan acquisition protocol (Nation et al. 2019, Online Methods). -/
noncomputable def witnessAIF : BiExpAIF where
  A1 := 2
  A2 := 1
  alpha1 := 1
  alpha2 := 1 / 10
  hA1 := by norm_num
  hA2 := by norm_num
  halpha1 := by norm_num
  halpha2 := by norm_num

/-- Non-vacuity witness evaluated with physiological hippocampal BBB permeability
`K_trans = 10⁻³ min⁻¹`, intravascular plasma volume `v_p = 0.03`, `witnessAIF` (`AUC_∞ = 12 mM·min`),
and the logistic classification boundary (`η = 0`, `p = 1/2`, `Odds = 1`). -/
theorem nonvacuous :
    biExpConc witnessAIF 0 = 3 ∧
    biExpIntegralClosed witnessAIF 0 = 0 ∧
    biExpTotalAUC witnessAIF = 12 ∧
    tissueConc (1 / 1000) (3 / 100) (biExpConc witnessAIF) 0 = 9 / 100 ∧
    patlakRatio (1 / 1000) (3 / 100) (biExpConc witnessAIF) 0 = 3 / 100 ∧
    logisticProb 0 = 1 / 2 ∧
    odds (logisticProb 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold biExpConc witnessAIF; norm_num
  · unfold biExpIntegralClosed witnessAIF; norm_num
  · unfold biExpTotalAUC witnessAIF; norm_num
  · unfold tissueConc extravascularLeakage aifIntegral biExpConc witnessAIF
    rw [intervalIntegral.integral_same]
    norm_num
  · unfold patlakRatio tissueConc extravascularLeakage aifIntegral biExpConc witnessAIF
    rw [intervalIntegral.integral_same]
    norm_num
  · unfold logisticProb; norm_num
  · unfold odds logisticProb; norm_num

end BioProblems.Statements.PatlakBBBPermeability
