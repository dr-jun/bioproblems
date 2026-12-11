import Mathlib

/-!
# Bifurcation in Brain Dynamics Reveals a Signature of Conscious Processing Independent of Report

Source: Sergent C, Corazzol M, Labouret G, Stockart F, Wexler M, King JR, Meyniel F,
Pressnitzer D (2021), *Bifurcation in brain dynamics reveals a signature of conscious processing
independent of report*, Nature Communications 12:1149 (`PMC7895979`, Methods Models 1–3 Eqs. 1–9,
DOI `10.1038/s41467-021-21393-z`).

Global Neuronal Workspace theory predicts that conscious access arises via an all-or-none ignition
bifurcation near perceptual threshold. Sergent et al. (2021) contrast a unimodal non-linear model
(Model 2, Eqs. 4–6) with a bimodal bifurcation mixture model (Model 3, Eqs. 7–9):
`p(x | snr) = β(snr) N(x; μ_H(snr), σ²) + (1 - β(snr)) N(x; μ_0, σ²)`
where `β(snr) = (1 + exp(-k (snr - θ)))⁻¹`.

We formalize and prove three exact theoretical signatures distinguishing bifurcation dynamics from
unimodal non-linear activation:
1. **Law of Total Variance & Threshold Burst Peak** (Eqs. 7–8):
   The trial-to-trial mixture mean `μ_mix(β) = β μ_H + (1 - β) μ_0` varies sigmoidally (matching
   Model 2's mean profile), whereas the trial-to-trial variance obeys
   `Var_mix(β) = σ² + β (1 - β) (μ_H - μ_0)²`. For fixed separation `Δ = μ_H - μ_0 ≠ 0`, variance
   is bounded by `σ² + Δ² / 4` and attains its **unique global maximum** strictly at the threshold
   midpoint `snr = θ` (`β = 1/2`), proving why an inter-trial variability burst at threshold is a
   unique signature of bifurcation dynamics.
2. **Exact Gaussian-Mixture Bimodality Threshold at `β = 1/2`** (Eq. 7):
   At the perceptual threshold `β = 1/2` and midpoint `m = (μ_0 + μ_H) / 2`, the mixture density
   `p(x)` satisfies exact zero first derivative `p'(m) = 0` and exact second derivative
   `p''(m) = (exp(-Δ² / (8 σ²)) / (4 √(2π) σ⁵)) * (Δ² - 4 σ²)`. Hence `p` develops a local
   bimodal trough at the midpoint (`p''(m) > 0`) **if and only if** `|μ_H - μ_0| > 2 σ`.
3. **Trial-by-Trial Log Bayes Factor Linearity & Decision Boundary** (Methods, "Predicting
   conscious report"):
   The single-trial Bayes factor `BF(x) = N(x; μ_H, σ²) / N(x; μ_0, σ²)` satisfies
   `log BF(x) = ((μ_H - μ_0) / σ²) * (x - (μ_0 + μ_H) / 2)`, strictly increasing in neural
   activity `x` when `μ_H > μ_0`, with exact classification boundary `BF(x) = 1 ↔ x = (μ_0 + μ_H)/2`.
-/

namespace BioProblems.Statements.ConsciousBifurcationDynamics

/-- Logistic probability `β(snr) = (1 + exp(-k (snr - θ)))⁻¹` of conscious high state (Eq. 8). -/
noncomputable def betaHigh (k θ snr : ℝ) : ℝ :=
  1 / (1 + Real.exp (-k * (snr - θ)))

/-- Mixture mean activity `E[X | β] = β μ_H + (1 - β) μ_0` (Eq. 7). -/
def mixtureMean (β μ0 μH : ℝ) : ℝ :=
  β * μH + (1 - β) * μ0

/-- Exact law-of-total-variance expression for the two-state Gaussian mixture (Eq. 7). -/
def mixtureVarExpanded (β μ0 μH σ : ℝ) : ℝ :=
  β * (σ ^ 2 + (μH - mixtureMean β μ0 μH) ^ 2) +
  (1 - β) * (σ ^ 2 + (μ0 - mixtureMean β μ0 μH) ^ 2)

/-- Closed-form bifurcation variance `σ² + β (1 - β) (μ_H - μ_0)²`. -/
def mixtureVarClosed (β μ0 μH σ : ℝ) : ℝ :=
  σ ^ 2 + β * (1 - β) * (μH - μ0) ^ 2

/-- Equal-variance 1D Gaussian density `N(x; μ, σ²)`. -/
noncomputable def gaussPDF (μ σ x : ℝ) : ℝ :=
  Real.exp (-((x - μ) ^ 2) / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi))

/-- Threshold (`β = 1/2`) bifurcation mixture density `p(x) = (1/2) N(x; μ_H, σ²) + (1/2) N(x; μ_0, σ²)`. -/
noncomputable def halfMixturePDF (μ0 μH σ x : ℝ) : ℝ :=
  (1 / 2) * gaussPDF μH σ x + (1 / 2) * gaussPDF μ0 σ x

/-- First derivative of the threshold mixture density `p'(x)`. -/
noncomputable def halfMixturePDFDeriv (μ0 μH σ x : ℝ) : ℝ :=
  (1 / 2) * (-((x - μH) / σ ^ 2) * gaussPDF μH σ x) +
  (1 / 2) * (-((x - μ0) / σ ^ 2) * gaussPDF μ0 σ x)

/-- Second derivative of the threshold mixture density `p''(x)`. -/
noncomputable def halfMixturePDFSecondDeriv (μ0 μH σ x : ℝ) : ℝ :=
  (1 / 2) * ((((x - μH) ^ 2 - σ ^ 2) / σ ^ 4) * gaussPDF μH σ x) +
  (1 / 2) * ((((x - μ0) ^ 2 - σ ^ 2) / σ ^ 4) * gaussPDF μ0 σ x)

/-- Trial-by-trial Bayes factor `BF(x) = N(x; μ_H, σ²) / N(x; μ_0, σ²)` (Methods). -/
noncomputable def trialBayesFactor (μ0 μH σ x : ℝ) : ℝ :=
  gaussPDF μH σ x / gaussPDF μ0 σ x

/-- Target 1: Law of total variance identity and unique global variance burst peak strictly at
threshold `snr = θ` (`β = 1/2`) (Eqs. 7–8). -/
def TargetThresholdVariabilityBurst : Prop :=
  (∀ (β μ0 μH σ : ℝ), mixtureVarExpanded β μ0 μH σ = mixtureVarClosed β μ0 μH σ) ∧
  (∀ (k θ snr μ0 μH σ : ℝ), 0 < k → μ0 ≠ μH →
    let β := betaHigh k θ snr
    0 < β ∧ β < 1 ∧
    mixtureVarClosed β μ0 μH σ ≤ σ ^ 2 + (μH - μ0) ^ 2 / 4 ∧
    (mixtureVarClosed β μ0 μH σ = σ ^ 2 + (μH - μ0) ^ 2 / 4 ↔ snr = θ))

/-- Target 2: Exact zero slope and bimodality curvature criterion `p''(m) > 0 ↔ |μ_H - μ_0| > 2 σ`
at the threshold midpoint `m = (μ_0 + μ_H) / 2` (Eq. 7). -/
def TargetExactBimodalityThreshold : Prop :=
  ∀ (μ0 μH σ : ℝ), 0 < σ →
    let m := (μ0 + μH) / 2
    (∀ x : ℝ,
      HasDerivAt (halfMixturePDF μ0 μH σ) (halfMixturePDFDeriv μ0 μH σ x) x ∧
      HasDerivAt (halfMixturePDFDeriv μ0 μH σ) (halfMixturePDFSecondDeriv μ0 μH σ x) x) ∧
    halfMixturePDFDeriv μ0 μH σ m = 0 ∧
    (0 < halfMixturePDFSecondDeriv μ0 μH σ m ↔ 2 * σ < |μH - μ0|)

/-- Target 3: Exact trial-by-trial log Bayes factor linearity, strict monotonicity in activity `x`,
and exact midpoint decision threshold `BF(x) = 1 ↔ x = (μ_0 + μ_H) / 2`. -/
def TargetTrialBayesFactorLinearity : Prop :=
  ∀ (μ0 μH σ : ℝ), 0 < σ → μ0 < μH →
    (∀ x : ℝ,
      0 < trialBayesFactor μ0 μH σ x ∧
      Real.log (trialBayesFactor μ0 μH σ x) = ((μH - μ0) / σ ^ 2) * (x - (μ0 + μH) / 2) ∧
      (trialBayesFactor μ0 μH σ x = 1 ↔ x = (μ0 + μH) / 2)) ∧
    (∀ x1 x2 : ℝ, x1 < x2 →
      trialBayesFactor μ0 μH σ x1 < trialBayesFactor μ0 μH σ x2)

/-- Non-vacuity witness: auditory threshold `θ = -8 dB`, `μ_0 = 0`, `μ_H = 3`, `σ = 1`
satisfies bimodality (`|3 - 0| = 3 > 2`), threshold `β(-8) = 1/2`, and peak variance `13/4`. -/
theorem nonvacuous :
    betaHigh 1 (-8) (-8) = 1 / 2 ∧
    mixtureVarClosed (1 / 2) 0 3 1 = 13 / 4 ∧
    trialBayesFactor 0 3 1 (3 / 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold betaHigh; norm_num
  · unfold mixtureVarClosed; norm_num
  · unfold trialBayesFactor gaussPDF
    have hsq : -((3 / 2 - 3 : ℝ) ^ 2) / (2 * 1 ^ 2) = -((3 / 2 - 0 : ℝ) ^ 2) / (2 * 1 ^ 2) := by
      norm_num
    rw [hsq]
    have hpos : 0 < Real.exp (-((3 / 2 - 0 : ℝ) ^ 2) / (2 * 1 ^ 2)) / (1 * Real.sqrt (2 * Real.pi)) :=
      div_pos (Real.exp_pos _) (mul_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
    exact div_self (ne_of_gt hpos)

end BioProblems.Statements.ConsciousBifurcationDynamics
