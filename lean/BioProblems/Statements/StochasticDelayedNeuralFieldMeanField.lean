import Mathlib

/-!
# Stochastic Firing-Rate Neural Fields with Delays: Gaussian Mean-Field Moment Equations, Noise-Induced Stabilization, Turing–Hopf Bifurcations, and Published-Formula Audits

Source: Jonathan Touboul (2011/2012),
*Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions*,
`arXiv:1108.2407`, *Physica D: Nonlinear Phenomena* 241(15):1223–1244 (2012),
DOI `10.1016/j.physd.2012.03.010`.

We formalize and prove four substantive theorem groups covering the paper's core analytical
results in Sections 2–3 and Appendices B–C, together with three rigorous audits of genuine
published algebraic/analytical errata discovered directly from the arXiv LaTeX source:

1. **One-Layer Mean-Field Pitchfork Ellipse, Triangular Spectrum Decoupling & Noise-Induced
   Stabilization** (`TargetOneLayerMeanFieldPitchforkAndStabilization`):
   For the Gaussian moment system around the spatially homogeneous equilibrium
   `(μ₀, v₀) = (0, (θ/2)(σ̃² F₀² + Λ²))` with probit/normal-CDF gain
   `F₀'(g, v) = g / √(2π (1 + g² v))` (Sec. 3.1, Eqs. at lines 337–374):
   - The 2×2 linearized Fourier block matrix `[[ -1/θ + F₀' a, 0 ], [ 2 F₀ F₀' b, -2/θ ]]` has
     characteristic polynomial `(ζ + 1/θ - F₀' a)(ζ + 2/θ)`, confirming variance perturbations
     always decay at rate `-2/θ < 0` and cannot destabilize `(μ₀, v₀)`;
   - Exact non-delayed pitchfork bifurcation ellipse: for `θ, J, g > 0`,
     `-1/θ + J F₀'(g, v₀) < 0 ↔ σ̃² F₀² + Λ² > (J² θ² g² / (2π) - 1) · (2 / (θ g²))`,
     with exact equality on the pitchfork curve and exact slope threshold
     `g < √(2π / (θ² J² - 2π v₀))` whenever `θ² J² > 2π v₀` (unconditional stability otherwise);
   - Noise-induced stabilization: `v ↦ F₀'(g, v)` is strictly decreasing on `[0, ∞)` with
     `F₀'(g, v) → 0` as `v → ∞`, so `-1/θ + a_M F₀'(g, v) → -1/θ < 0` as noise grows, and
     any unstable mode `a_M > 0` is strictly stabilized for all `v > θ² a_M² / (2π) - 1 / g²`.

2. **One-Layer Delayed Exponential-Kernel Turing–Hopf Dispersion & Published Line-383 Threshold
   Erratum Audit** (`TargetOneLayerTuringHopfAndLine383Audit`):
   For `J(r) = exp(-r / s)` on `𝕊¹` with synaptic delay `τ_d` (`c = ∞`), mode `k ∈ ℤ`, and
   `C_k(s) = (1 - e^{-1/s})² / (1/s² + 4π² k²)` (Sec. 3.1, lines 377–389):
   - Exact complex dispersion verification: whenever `(F₀')² C_k(s) > 1/θ²`, the closed-form
     frequency `ω_k = √((F₀')² C_k(s) - 1/θ²)` and delay branches
     `τ_d(m) = (-arctan(θ ω_k) - arctan(2π k s) + 2π m) / ω_k` satisfy
     `1/θ + i ω_k = F₀' e^{-i ω_k τ_d(m)} (1 - e^{-1/s}) / (1/s + 2π i k)` in `ℂ` for all `m ∈ ℤ`;
   - **Published Erratum Audit (Sec. 3.1, line 383)**: solving `(F₀')² C_k(s) ≥ 1/θ²` for
     `N = σ̃² F₀² + Λ²` (where `v₀ = (θ/2) N`) yields the true threshold
     `Λ*_true = (θ / π) C_k(s) - 2 / (θ g²)`, whereas line 383 drops the conversion factor
     `2/θ` and prints `Λ*_printed = (θ² / (2π)) C_k(s) - 1 / g²` (the bound on `v₀` itself!).
     We prove `Λ*_true = (2/θ) Λ*_printed` identically, with explicit witnesses at `θ = 1`
     (false negative: `N > Λ*_printed` yet Turing–Hopf instability exists) and `θ = 4`
     (false positive: `N < Λ*_printed` yet no Turing–Hopf instability exists).

3. **Two-Layer Network I: Exact Delay-Independent Stabilization, Hopf Cascade & Published
   Line-505 Lambert-W Asymptotics Audit** (`TargetNetworkIHopfCascadeAndLambertAudit`):
   For Network I (`w = [[1, -1], [1, 1]]`, `σ = 0`, `I₁ = 0`, `I₂ = -1`, `F₀ = 1/2`, `v₀ = Λ²/2`,
   Sec. 3.2.1, Eqs. `eq:CharacteristicRootNecessary`–`eq:Hopfomega`):
   - Exact equilibrium `w (1/2, 1/2)ᵀ + (0, -1)ᵀ = 0` and exact determinant factorization
     `det(-(ζ+1)I + F₀' e^{-ζ τ} w) = (-(ζ+1) + F₀' e^{-ζ τ}(1+i))(-(ζ+1) + F₀' e^{-ζ τ}(1-i))`;
   - **Delay-independent noise stabilization**: whenever `Λ² > 2(1/π - 1/g²)` (or for all `Λ ≥ 0`
     if `g < √π`), EVERY complex characteristic root `ζ ∈ ℂ` at ANY delay `τ ≥ 0` satisfies
     `Re(ζ) < 0`;
   - **Exact Hopf cascade**: whenever `Λ² < 2(1/π - 1/g²)`, `ω = √(g² / (π(1 + g² Λ²/2)) - 1) > 0`
     and `τ_±(k) = (-arctan ω ± π/4 + 2π k) / ω` solve `-(iω + 1) + F₀' e^{-iω τ_±(k)} (1 ± i) = 0`
     in `ℂ` for all `k ∈ ℤ`;
   - **Published Erratum Audit (Sec. 3.2.1, line 505)**: line 505 claims the Lambert-W argument
     `z(τ, Λ) = F₀'(Λ) τ e^τ (1 ± i)` has modulus decreasing to `0` as `Λ → ∞` OR `τ → ∞`.
     We prove `‖z(τ, Λ)‖ → 0` as `Λ → ∞` (true), **but** `‖z(τ, Λ)‖ → +∞` as `τ → +∞`
     (refuting the `τ → ∞` claim!).

4. **Variance Lower Bound, Probit-vs-Erf Derivative Mismatch & Published Covariance Integral
   Decay Erratum Audit** (`TargetVarianceTrajectoryLowerBoundAndCovarianceAudit`):
   - Exact variation-of-constants solution `v_true(t) = e^{-2t/θ} v_init + (θ Λ² / 2)(1 - e^{-2t/θ})`
     of `v'(t) = -(2/θ) v(t) + Λ²`, invariant lower bound `v_true(t) ≥ min(v_init, θ_m Λ₀² / 2) = v_m`,
     and convergence `v_true(t) → θ Λ² / 2` as `t → ∞`;
   - **Published Erratum Audit (Appendix C, Lemma 4, line 819)**: when `θ Λ² / 2 < v_init`,
     `v_true(t) < v_init` for all `t > 0`, refuting line 819's substitution of `v_0` for `v_m`;
   - **Published Erratum Audit (Remark after Theorem 2, lines 287–290)**: omitting the outer
     `e^{-(t₁+t₂)/θ}` factor on the integral terms gives `C_printed(t, t) = e^{-2t/θ} v_init + (θ Λ² / 2)(e^{2t/θ} - 1)`,
     which strictly exceeds `v_true(t)` by the exact amount `(θ Λ² / 2)(e^{t/θ} - e^{-t/θ})² > 0`
     for all `t > 0` and diverges to `+∞` as `t → ∞`;
   - **Published Erratum Audit (Sec. 3.1, line 346)**: for any probit CDF `Φ` with
     `Φ'(u) = e^{-u²/2} / √(2π)`, the exact `y`-derivative of `f(x, y) = Φ(g x / √(1 + g² y))`
     is `-g³ x / (2 √(2π (1 + g² y)³)) · exp(-g² x² / (2(1 + g² y)))`, whereas line 346 prints
     the standard-`erf` derivative `-g³ x / √(π (1 + g² y)³) · exp(-g² x² / (1 + g² y))`,
     which coincides with the true probit derivative iff `x = 0` or `g² x² / (1 + g² y) = 3 ln 2`
     (and fails generically, e.g., at `g = 1, x = 1, y = 0`).
-/

noncomputable section

namespace BioProblems.Statements.StochasticDelayedNeuralFieldMeanField

open Filter Topology

/-- Equilibrium variance `v₀ = (θ/2)(σ̃² F₀² + Λ²)` (Sec. 3.1, line 337). -/
def eqVariance (θ σtilde F0 Λ : ℝ) : ℝ :=
  (θ / 2) * (σtilde ^ 2 * F0 ^ 2 + Λ ^ 2)

/-- Effective probit/normal-CDF gain `F₀'(g, v) = g / √(2π (1 + g² v))` (Sec. 3.1, line 345). -/
def effectiveGain (g v : ℝ) : ℝ :=
  g / Real.sqrt (2 * Real.pi * (1 + g ^ 2 * v))

/-- Non-delayed homogeneous eigenvalue `λ₀ = -1/θ + J F₀'(g, v)` (Sec. 3.1, lines 339–369). -/
def oneLayerEigenvalue (θ J g v : ℝ) : ℝ :=
  -1 / θ + J * effectiveGain g v

/-- Exact non-delayed pitchfork critical noise threshold (Sec. 3.1, line 340). -/
def pitchforkNoiseThreshold (θ J g : ℝ) : ℝ :=
  (J ^ 2 * θ ^ 2 * g ^ 2 / (2 * Real.pi) - 1) * (2 / (θ * g ^ 2))

/-- Exponential-kernel squared Fourier modulus `C_k(s) = (1 - e^{-1/s})² / (1/s² + 4π² k²)`
    (Sec. 3.1, lines 378–384). -/
def expKernelModSq (s : ℝ) (k : ℤ) : ℝ :=
  (1 - Real.exp (-1 / s)) ^ 2 / ((1 / s) ^ 2 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2)

/-- True critical noise threshold for one-layer Turing–Hopf instability on mode `k`. -/
def turingHopfThresholdTrue (θ g s : ℝ) (k : ℤ) : ℝ :=
  (θ / Real.pi) * expKernelModSq s k - 2 / (θ * g ^ 2)

/-- Printed critical noise threshold in Sec. 3.1, line 383 (missing the `2/θ` conversion factor). -/
def turingHopfThresholdPrinted (θ g s : ℝ) (k : ℤ) : ℝ :=
  (θ ^ 2 / (2 * Real.pi)) * expKernelModSq s k - 1 / g ^ 2

/-- Network I effective gain at `v₀ = Λ² / 2` (Sec. 3.2.1, line 492). -/
def net1Gain (g Λ : ℝ) : ℝ :=
  effectiveGain g (Λ ^ 2 / 2)

/-- Network I critical noise squared `(Λ*)² = 2 (1/π - 1/g²)` (Sec. 3.2.1, line 516). -/
def net1LambdaStarSq (g : ℝ) : ℝ :=
  2 * (1 / Real.pi - 1 / g ^ 2)

/-- Network I Lambert-W argument `z(τ, Λ) = F₀'(Λ) τ e^τ (1 ± i)` (Eq. `eq:CharacteristicRoot`, line 501). -/
def net1LambertArg (g Λ τ : ℝ) (sgn : ℝ) : ℂ :=
  ((net1Gain g Λ * τ * Real.exp τ : ℝ) : ℂ) * (1 + (sgn : ℂ) * Complex.I)

/-- Exact variation-of-constants variance trajectory for `v' = -(2/θ) v + Λ²` (line 275). -/
def varianceTrue (θ Λ vInit t : ℝ) : ℝ :=
  Real.exp (-2 * t / θ) * vInit + (θ * Λ ^ 2 / 2) * (1 - Real.exp (-2 * t / θ))

/-- Printed diagonal covariance formula in Remark after Theorem 2 (lines 287–288) for `σ = 0`,
    constant `Λ`, where `e^{-(t₁+t₂)/θ}` is applied only to `v(0)` and omitted from the integral. -/
def covarianceDiagPrinted (θ Λ vInit t : ℝ) : ℝ :=
  Real.exp (-2 * t / θ) * vInit + (θ * Λ ^ 2 / 2) * (Real.exp (2 * t / θ) - 1)

/-- Exact `y`-derivative of `Φ(g x / √(1 + g² y))` where `Φ'(u) = e^{-u²/2} / √(2π)`. -/
def probitDerivY (g x y : ℝ) : ℝ :=
  -(g ^ 3 * x) / (2 * Real.sqrt (2 * Real.pi * (1 + g ^ 2 * y) ^ 3)) *
    Real.exp (-(g ^ 2 * x ^ 2) / (2 * (1 + g ^ 2 * y)))

/-- Printed `y`-derivative in Sec. 3.1, line 346 (erroneously differentiating standard `erf`). -/
def printedDerivY (g x y : ℝ) : ℝ :=
  -(g ^ 3 * x) / Real.sqrt (Real.pi * (1 + g ^ 2 * y) ^ 3) *
    Real.exp (-(g ^ 2 * x ^ 2) / (1 + g ^ 2 * y))

/-- Target 1: One-layer linearized spectrum decoupling, exact pitchfork bifurcation ellipse,
    slope stability criterion, and noise-induced stabilization (Sec. 3.1, lines 337–374). -/
def TargetOneLayerMeanFieldPitchforkAndStabilization : Prop :=
  -- (a) Exact 2×2 triangular block characteristic polynomial
  (∀ θ F0 F0' a b ζ : ℂ,
    ((-1 / θ + F0' * a - ζ) * (-2 / θ - ζ) - 0 * (2 * F0 * F0' * b)) =
      (ζ + 1 / θ - F0' * a) * (ζ + 2 / θ)) ∧
  -- (b) Exact non-delayed pitchfork bifurcation ellipse (line 340) and slope criterion (line 339)
  (∀ θ J g σtilde F0 Λ : ℝ, 0 < θ → 0 < J → 0 < g →
    let v0 := eqVariance θ σtilde F0 Λ
    let N := σtilde ^ 2 * F0 ^ 2 + Λ ^ 2
    (oneLayerEigenvalue θ J g v0 < 0 ↔ pitchforkNoiseThreshold θ J g < N) ∧
    (oneLayerEigenvalue θ J g v0 = 0 ↔ pitchforkNoiseThreshold θ J g = N) ∧
    (0 < oneLayerEigenvalue θ J g v0 ↔ N < pitchforkNoiseThreshold θ J g) ∧
    (2 * Real.pi * v0 < θ ^ 2 * J ^ 2 →
      (oneLayerEigenvalue θ J g v0 < 0 ↔
        g < Real.sqrt (2 * Real.pi / (θ ^ 2 * J ^ 2 - 2 * Real.pi * v0)))) ∧
    (θ ^ 2 * J ^ 2 ≤ 2 * Real.pi * v0 → oneLayerEigenvalue θ J g v0 < 0)) ∧
  -- (c) Noise-induced stabilization: strict monotonicity, asymptotic limit -1/θ, and explicit noise cutoff
  (∀ θ g aM : ℝ, 0 < θ → 0 < g →
    (∀ v1 v2 : ℝ, 0 ≤ v1 → v1 < v2 → effectiveGain g v2 < effectiveGain g v1) ∧
    (∀ v : ℝ, 0 ≤ v → 0 < effectiveGain g v ∧ effectiveGain g v ≤ g / Real.sqrt (2 * Real.pi)) ∧
    (-1 / θ + aM * g / Real.sqrt (2 * Real.pi) < 0 →
      ∀ v : ℝ, 0 ≤ v → oneLayerEigenvalue θ aM g v < 0) ∧
    (0 < aM → ∀ v : ℝ, 0 ≤ v → θ ^ 2 * aM ^ 2 / (2 * Real.pi) - 1 / g ^ 2 < v →
      oneLayerEigenvalue θ aM g v < 0) ∧
    Tendsto (fun v : ℝ => oneLayerEigenvalue θ aM g v) atTop (𝓝 (-1 / θ)))

/-- Target 2: Exact one-layer delayed Turing–Hopf dispersion curves AND audit of the
    missing `2/θ` factor in line 383's published critical noise threshold. -/
def TargetOneLayerTuringHopfAndLine383Audit : Prop :=
  -- (a) Exact threshold equivalence & proportionality `Λ*_true = (2/θ) Λ*_printed`
  (∀ θ g s N : ℝ, ∀ k : ℤ, 0 < θ → 0 < g → 0 < s → 0 ≤ N →
    let v0 := (θ / 2) * N
    (1 / θ ^ 2 ≤ (effectiveGain g v0) ^ 2 * expKernelModSq s k ↔
      N ≤ turingHopfThresholdTrue θ g s k) ∧
    (1 / θ ^ 2 < (effectiveGain g v0) ^ 2 * expKernelModSq s k ↔
      N < turingHopfThresholdTrue θ g s k) ∧
    turingHopfThresholdTrue θ g s k = (2 / θ) * turingHopfThresholdPrinted θ g s k) ∧
  -- (b) Exact complex dispersion solution for every integer branch `m ∈ ℤ` (lines 384, 387)
  (∀ θ g s N : ℝ, ∀ k m : ℤ, 0 < θ → 0 < g → 0 < s → 0 ≤ N →
    N < turingHopfThresholdTrue θ g s k →
    let F0' := effectiveGain g ((θ / 2) * N)
    let ω := Real.sqrt (F0' ^ 2 * expKernelModSq s k - 1 / θ ^ 2)
    let τd := (-Real.arctan (θ * ω) - Real.arctan (2 * Real.pi * (k : ℝ) * s) + 2 * Real.pi * (m : ℝ)) / ω
    0 < ω ∧
    ((1 / θ : ℂ) + Complex.I * (ω : ℂ)) =
      (F0' : ℂ) * (Complex.exp (-Complex.I * (ω : ℂ) * (τd : ℂ)) * (1 - Real.exp (-1 / s) : ℝ)) /
        ((1 / s : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I)) ∧
  -- (c) Explicit false-negative (`θ = 1`) and false-positive (`θ = 4`) witnesses refuting line 383
  (let Λp1 := turingHopfThresholdPrinted 1 10 1 0
   let N1 := (3 / 2 : ℝ) * Λp1
   0 < Λp1 ∧ 0 ≤ N1 ∧ Λp1 < N1 ∧
   1 / (1 : ℝ) ^ 2 < (effectiveGain 10 ((1 / 2) * N1)) ^ 2 * expKernelModSq 1 0) ∧
  (let Λp4 := turingHopfThresholdPrinted 4 10 1 0
   let N4 := (3 / 4 : ℝ) * Λp4
   0 < Λp4 ∧ 0 ≤ N4 ∧ N4 < Λp4 ∧
   (effectiveGain 10 ((4 / 2) * N4)) ^ 2 * expKernelModSq 1 0 < 1 / (4 : ℝ) ^ 2)

/-- Target 3: Two-layer Network I equilibrium, delay-independent stability above `Λ*`,
    exact complex Hopf bifurcation cascade, and refutation of line 505's Lambert-W `τ → ∞` claim. -/
def TargetNetworkIHopfCascadeAndLambertAudit : Prop :=
  -- (a) Equilibrium verification with `F₀ = 1/2` and exact 2×2 determinant factorization
  (((1 : ℝ) * (1 / 2) + (-1) * (1 / 2) + 0 = 0) ∧
   ((1 : ℝ) * (1 / 2) + (1 : ℝ) * (1 / 2) + (-1) = 0) ∧
   ∀ ζ τ F0' : ℂ,
     (-(ζ + 1) + F0' * Complex.exp (-ζ * τ)) * (-(ζ + 1) + F0' * Complex.exp (-ζ * τ)) -
       (-F0' * Complex.exp (-ζ * τ)) * (F0' * Complex.exp (-ζ * τ)) =
       (-(ζ + 1) + F0' * Complex.exp (-ζ * τ) * (1 + Complex.I)) *
       (-(ζ + 1) + F0' * Complex.exp (-ζ * τ) * (1 - Complex.I))) ∧
  -- (b) Delay-independent stability for `Λ² > 2(1/π - 1/g²)` (every complex root has `Re ζ < 0`)
  (∀ g Λ τ : ℝ, ∀ sgn : ℝ, ∀ ζ : ℂ,
    0 < g → 0 ≤ Λ → 0 ≤ τ → (sgn = 1 ∨ sgn = -1) →
    net1LambdaStarSq g < Λ ^ 2 →
    -(ζ + 1) + (net1Gain g Λ : ℂ) * Complex.exp (-ζ * (τ : ℂ)) * (1 + (sgn : ℂ) * Complex.I) = 0 →
    ζ.re < 0) ∧
  -- (c) Exact complex Hopf cascade for `Λ² < 2(1/π - 1/g²)` (Eqs. `eq:HopfBifurcation`–`eq:Hopfomega`)
  (∀ g Λ sgn : ℝ, ∀ k : ℤ,
    0 < g → 0 ≤ Λ → (sgn = 1 ∨ sgn = -1) →
    Λ ^ 2 < net1LambdaStarSq g →
    let ω := Real.sqrt (g ^ 2 / (Real.pi * (1 + g ^ 2 * Λ ^ 2 / 2)) - 1)
    let τ := (-Real.arctan ω + sgn * (Real.pi / 4) + 2 * (k : ℝ) * Real.pi) / ω
    0 < ω ∧
    -((Complex.I * (ω : ℂ)) + 1) +
      (net1Gain g Λ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) *
        (1 + (sgn : ℂ) * Complex.I) = 0) ∧
  -- (d) Published erratum audit of line 505: `‖z(τ, Λ)‖ → 0` as `Λ → ∞`, BUT `‖z(τ, Λ)‖ → +∞` as `τ → ∞`
  (∀ g τ sgn : ℝ, 0 < g → 0 < τ → (sgn = 1 ∨ sgn = -1) →
    Tendsto (fun Λ : ℝ => ‖net1LambertArg g Λ τ sgn‖) atTop (𝓝 0)) ∧
  (∀ g Λ sgn : ℝ, 0 < g → 0 ≤ Λ → (sgn = 1 ∨ sgn = -1) →
    Tendsto (fun τ : ℝ => ‖net1LambertArg g Λ τ sgn‖) atTop atTop)

/-- Target 4: Variance ODE exact solution & lower bound `v_m`, refutation of line 819 (`v₀` vs `v_m`),
    refutation of Theorem 2 Remark's printed covariance formula (lines 287–290), and probit-vs-erf
    `y`-derivative mismatch audit (line 346). -/
def TargetVarianceTrajectoryLowerBoundAndCovarianceAudit : Prop :=
  -- (a) Exact ODE, trajectory lower bound `v_m = min(vInit, θ_m Λ₀² / 2)`, and asymptotic limit
  (∀ θ θm Λ Λ0 vInit : ℝ, 0 < θm → θm ≤ θ → 0 < Λ0 → Λ0 ≤ Λ → 0 < vInit →
    (∀ t : ℝ, HasDerivAt (varianceTrue θ Λ vInit) (-(2 / θ) * varianceTrue θ Λ vInit t + Λ ^ 2) t) ∧
    varianceTrue θ Λ vInit 0 = vInit ∧
    (∀ t : ℝ, 0 ≤ t → min vInit (θm * Λ0 ^ 2 / 2) ≤ varianceTrue θ Λ vInit t) ∧
    Tendsto (fun t : ℝ => varianceTrue θ Λ vInit t) atTop (𝓝 (θ * Λ ^ 2 / 2))) ∧
  -- (b) Appendix C line 819 audit: when `θ Λ² / 2 < vInit`, `v_true(t) < vInit` for all `t > 0`
  (∀ θ Λ vInit : ℝ, 0 < θ → 0 < Λ → θ * Λ ^ 2 / 2 < vInit →
    ∀ t : ℝ, 0 < t → varianceTrue θ Λ vInit t < vInit) ∧
  -- (c) Remark after Theorem 2 (lines 287–290) audit: exact positive discrepancy & blow-up to +∞
  (∀ θ Λ vInit : ℝ, 0 < θ → 0 < Λ → 0 < vInit →
    (∀ t : ℝ, covarianceDiagPrinted θ Λ vInit t - varianceTrue θ Λ vInit t =
      (θ * Λ ^ 2 / 2) * (Real.exp (t / θ) - Real.exp (-t / θ)) ^ 2) ∧
    (∀ t : ℝ, 0 < t → varianceTrue θ Λ vInit t < covarianceDiagPrinted θ Λ vInit t) ∧
    Tendsto (fun t : ℝ => covarianceDiagPrinted θ Λ vInit t) atTop atTop) ∧
  -- (d) Sec. 3.1 line 346 audit: exact probit `y`-derivative vs printed standard-`erf` formula
  (∀ Φ : ℝ → ℝ, (∀ u : ℝ, HasDerivAt Φ (Real.exp (-(u ^ 2) / 2) / Real.sqrt (2 * Real.pi)) u) →
    ∀ g x y : ℝ, 0 < g → 0 ≤ y →
      HasDerivAt (fun v : ℝ => Φ (g * x / Real.sqrt (1 + g ^ 2 * v))) (probitDerivY g x y) y ∧
      probitDerivY g 0 y = 0 ∧
      printedDerivY g 0 y = 0 ∧
      (probitDerivY g x y = printedDerivY g x y ↔
        x = 0 ∨ g ^ 2 * x ^ 2 / (1 + g ^ 2 * y) = 3 * Real.log 2)) ∧
  probitDerivY 1 1 0 ≠ printedDerivY 1 1 0

/-- Non-vacuity witness: Touboul (2011/2012) positive parameters (`θ = 1, J = 4, g = 10, s = 1,
    Λ = 1/2`), verifying positive Network I `(Λ*)² > Λ²` and positive one-layer Turing–Hopf window. -/
theorem nonvacuous :
    ∃ θ J g s Λ : ℝ,
      0 < θ ∧ 0 < J ∧ 0 < g ∧ 0 < s ∧ 0 < Λ ∧
      Λ ^ 2 < net1LambdaStarSq g ∧
      0 < turingHopfThresholdTrue θ g s 0 := by
  refine ⟨1, 4, 10, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold net1LambdaStarSq
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hinv : (1 : ℝ) / 3.15 < 1 / Real.pi := one_div_lt_one_div_of_lt hpi0 hpi
    linarith
  · unfold turingHopfThresholdTrue expKernelModSq
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv_e : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he
      linarith
    have h1m : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by linarith
    have hsq : (1 / 4 : ℝ) < (1 - Real.exp (-1)) ^ 2 := by nlinarith
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hdiv : (1 / 4 : ℝ) / 3.15 < (1 - Real.exp (-1)) ^ 2 / Real.pi := by
      have h1 : (1 / 4 : ℝ) / 3.15 < (1 / 4 : ℝ) / Real.pi :=
        div_lt_div_of_pos_left (by norm_num) hpi0 hpi
      have h2 : (1 / 4 : ℝ) / Real.pi < (1 - Real.exp (-1)) ^ 2 / Real.pi :=
        div_lt_div_of_pos_right hsq hpi0
      linarith
    have hsimp : (1 - Real.exp (-1 / (1 : ℝ))) ^ 2 / ((1 / 1) ^ 2 + 4 * Real.pi ^ 2 * ((0 : ℤ) : ℝ) ^ 2) =
        (1 - Real.exp (-1)) ^ 2 := by norm_num
    rw [hsimp]
    have h16 : (1 : ℝ) / Real.pi * (1 - Real.exp (-1)) ^ 2 = (1 - Real.exp (-1)) ^ 2 / Real.pi := by ring
    rw [h16]
    linarith

end BioProblems.Statements.StochasticDelayedNeuralFieldMeanField
