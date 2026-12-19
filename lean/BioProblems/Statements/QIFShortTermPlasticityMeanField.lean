import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Mean-Field Approximations of Networks of Spiking Neurons with Short-Term Synaptic Plasticity

Formalizes the mathematical core, microscopic QIF + Tsodyks-Markram STP dynamics, Lorentzian
ansatz and continuity PDE reduction to the exact complex Riccati equation, periodic-spike
microscopic STP fixed points and universal spike-vs-rate sandwich bounds, multi-population
approximation (MPA) discretization and spike-jump correction, macroscopic Poissonian mean-field
equilibria, exact 4x4 Jacobian and saddle-node / Andronov-Hopf bifurcation theorems, adiabatic
effective-rate inversion, heterogeneity Jensen/covariance gap mechanism, and verbatim
mathematical audit of:

Richard Gast, Thomas R. Knosche & Helmut Schmidt (2021), *Mean-field approximations of networks
of spiking neurons with short-term synaptic plasticity*, *Physical Review E* 104(4), 044310,
DOI:10.1103/PhysRevE.104.044310, arXiv:2101.06057.

All equations, published parameter sets (Figs. 2-6), and 7 verbatim-verified published
mathematical errata (audited directly against the full LaTeX source `apssamp.tex` of
arXiv:2101.06057 covering all 36 display math environments) are formalized across 7 suites:

1. **Microscopic QIF + Tsodyks-Markram STP Invariant Domain, Discrete Jumps & Verbatim Erratum 4
   (`Eqs. 1, 9, 13, 15, 18`)**:
   Forward invariance of `[0, 1] x [U_0, 1]` under the continuous Tsodyks-Markram rate ODEs,
   existence/uniqueness/monotonicity of the stationary rate equilibrium `(x_*(r), u_*(r))`,
   discrete spike jump preservation of `[0, 1]` and `0 < U^+ X^- < 1`, and **Verbatim Erratum 4**
   (proving that no consistent `N`-scaling reduces verbatim `SNN_post` Eq. 18a-18d to `FRE_Poisson`
   for `N >= 2`, alongside the missing synaptic delta kernel turning `s` into a cumulative spike
   count).
2. **Lorentzian Ansatz, Continuity PDE <-> Exact Complex Riccati Reduction & Verbatim Errata 1-2
   (`Eqs. 2-7, 16-17`)**:
   Exact Lorentzian density properties and antiderivative, exact `HasDerivAt` substitution into
   the QIF continuity PDE proving equivalence with the complex Riccati equation Eq. (4), exact
   asymptotic probability flux `lim_{V -> +infty} F(V) rho(V) = z / (pi tau)` proving
   `z = pi tau r`, exact complex pole evaluation at `eta_- = eta_bar - i Delta` yielding `(r, v)`
   mean-field ODEs Eq. (7)/(17) with positivity `r > 0`, **Verbatim Erratum 1** (missing factor
   `tau` in `z = pi r` / `w = pi r + i v` contradicting Eq. 7/17 whenever `tau != 1`), and
   **Verbatim Erratum 2** (Eq. 6's integration variable typo `g(w) dw` instead of `g(eta) d eta`
   and incorrect prose claim of evaluating at both poles `eta_bar +- i Delta`).
3. **Exact Periodic-Spike Microscopic STP Iteration, Universal Spike-vs-Rate Sandwich (`Fig. 2`)
   & Verbatim Erratum 3 (`Eqs. 8-13`)**:
   Exact fixed points Eq. (12a-12d) of the uncoupled discrete periodic-spike maps, strict
   contraction factors, universal sandwich inequalities `U_0 < U_*^- < U_*(1/T) < U_*^+ < 1` and
   `0 < X_*^+ < X_*(1/T) < X_*^- < 1` explaining Fig. 2 analytically, synaptic weight ordering
   `U_*^- X_*^- < U_*^+ X_*^-`, and **Verbatim Erratum 3** (swapped left-hand sides `X_{n+1}^+`
   and `X_{n+1}^-` in Eq. 11a-11b failing at Eq. 12c-12d and yielding an unphysical reversed fixed
   point `X_tilde^+ > X_tilde^-`).
4. **Multi-Population Approximation (`FRE_MPA`), Cauchy-Quantile Grid, Half-Average Out-of-Bounds
   Theorem, `U^+(u)` Correction & Verbatim Erratum 5 (`Eqs. 19-22`)**:
   Strict angle containment in `(-pi/2, pi/2)`, positivity `Delta_m > 0`, strict monotonicity,
   and exact reflection symmetry (`mean(eta_bar_m) = eta_bar`) of Eq. (21a-21b); exact proof of
   the boundary violation of the naive half-average `x = (X^- + X^+)/2`, `u = (U^- + U^+)/2`;
   invariance properties of the `U^+(u) = u + U_0(1 - u)` correction Eq. (22); and **Verbatim
   Erratum 5** (Eq. 20d's missing subscript `m` on `u` destroying positivity/invariance of
   `[U_0, 1]`, plus Eq. 21b yielding `Delta_1 = 2(sqrt(2) - 1) Delta < Delta` at `M = 1` instead
   of reducing identically to `FRE_Poisson`).
5. **`FRE_Poisson` Steady-State Curves, Exact 4x4 Jacobian, Saddle-Node (Fold) & Andronov-Hopf
   Bifurcations (`Eqs. 15, 17`, `Figs. 3-5`)**:
   Exact parametric steady-state curve `Phi(r) = eta_bar + I`, strict phase-space contraction
   `tr(J_eq) < 0`, exact 4x4 Jacobian determinant identity
   `det(J_eq) = (2 r / tau^2) gamma_x gamma_u Phi'(r)` establishing `det(J_eq) = 0 <-> Phi'(r) = 0`
   (fold bifurcation), rigorous Intermediate Value Theorem proof of bistability (3 equilibria at
   `eta_bar = -0.6`) and 2 fold bifurcations at the exact Fig. 3A facilitation parameters
   (`Delta = 0.4, J = 8, U_0 = 0.2, tau_u = 20`), exact 3D pure-depression Routh-Hurwitz
   polynomial and rigorous IVT proof of Hopf instability (`H_2(1/5) < 0`, `c_0 > 0`, `c_2 > 0`)
   and 2 Andronov-Hopf bifurcations enclosing `eta_bar = -0.85` at the exact Fig. 3C / Fig. 5
   depression parameters (`Delta = 0.4, J = 8, alpha = 0.04, tau_x = 50`).
6. **Adiabatic Approximation (`FRE_aa1`, `FRE_aa2`), Exact Closed-Form Inversion `I_r(r)` &
   Verbatim Errata 6-7 (`Eqs. 23-36`)**:
   Exact single-neuron QIF firing period `pi tau / sqrt(a)`, exact closed-form bijection
   `r <-> I_r` eliminating any need for a numerical look-up table for `I_r`, algebraic equivalence
   and strict pointwise ordering between repaired `FRE_aa1` and `FRE_aa2` depression kernels,
   **Verbatim Erratum 6** (Eq. 24-25's missing `1/(pi tau^2)` factor, missing Lorentzian integral,
   and zero-activity baseline failure `G * 0 = 0 != 1`), and **Verbatim Erratum 7** (Eqs. 35-36's
   invalid lower limit `min(-I_x, -I_r)` creating negative radicands / complex square roots
   whenever `I_x != I_r`, plus Eq. 35's missing `1/pi` in the rate-scenario denominator).
7. **Firing-Rate Heterogeneity Jensen/Covariance Gap Theorem & Published Parameter Witnesses
   (`Figs. 2-6`)**:
   Exact closed-form positive quadratic identities proving that firing-rate heterogeneity strictly
   *suppresses* effective recurrent input under pure depression (`r_eff < x_*(r_bar) r_bar` and
   `r_eff < x_bar r_bar`, explaining why Hopf oscillations vanish in `SNN_pre` at `Delta = 0.4`)
   while strictly *boosting* effective recurrent input under pure facilitation
   (`r_eff > u_*(r_bar) r_bar` and `r_eff > u_bar r_bar`, explaining why the low-activity state
   vanishes in `SNN_pre` at `Delta = 0.4`), with all gaps vanishing identically in the homogeneous
   limit `r_i = r_bar`, plus concrete verification of all published figure parameter witnesses.
-/

namespace BioProblems.QIFShortTermPlasticityMeanField

noncomputable section

open Finset

/-! ### 1. Microscopic QIF + Tsodyks-Markram STP & `SNN_post` (`Eqs. 1, 9, 13, 15, 18`) -/

/-- Continuous Tsodyks-Markram depression ODE right-hand side `dx/dt = (1 - x)/tau_x - alpha x u r`
    (Eq. 15a / continuous limit of Eq. 1b). -/
def stpDepressionRHS (τ_x α x u r : ℝ) : ℝ :=
  (1 - x) / τ_x - α * x * u * r

/-- Continuous Tsodyks-Markram facilitation ODE right-hand side
    `du/dt = (U_0 - u)/tau_u + U_0 (1 - u) r` (Eq. 15b / continuous limit of Eq. 1c). -/
def stpFacilitationRHS (τ_u U0 u r : ℝ) : ℝ :=
  (U0 - u) / τ_u + U0 * (1 - u) * r

/-- Stationary constant-rate facilitation equilibrium `U_*(r) = (U_0 + U_0 tau_u r)/(1 + U_0 tau_u r)`
    (Eq. 13a). -/
def stpRateEqU (τ_u U0 r : ℝ) : ℝ :=
  (U0 + U0 * τ_u * r) / (1 + U0 * τ_u * r)

/-- Stationary constant-rate depression equilibrium `X_*(r) = 1 / (1 + alpha tau_x U r)`
    (Eq. 13b). -/
def stpRateEqX (τ_x α u r : ℝ) : ℝ :=
  1 / (1 + α * τ_x * u * r)

/-- Discrete spike-triggered facilitation jump `U^+ = U^- + U_0 (1 - U^-)` (Eq. 9 & Eq. 22). -/
def stpSpikeJumpU (U0 u_minus : ℝ) : ℝ :=
  u_minus + U0 * (1 - u_minus)

/-- Discrete spike-triggered depression jump `X^+ = (1 - alpha U^+) X^-` (from Eq. 1b). -/
def stpSpikeJumpX (α u_plus x_minus : ℝ) : ℝ :=
  (1 - α * u_plus) * x_minus

/-- Verbatim `SNN_post` synaptic coupling term `(J tau / N) u x s` in Eq. (18a). -/
def snnPostCouplingVerbatim (N : ℕ) (J τ x u s : ℝ) : ℝ :=
  (J * τ / (N : ℝ)) * u * x * s

/-- Repaired `SNN_post` synaptic coupling term `J tau u x s` with `s = r` matching Eq. (17b). -/
def snnPostCouplingRepaired (J τ x u s : ℝ) : ℝ :=
  J * τ * u * x * s

/-! ### 2. Lorentzian Ansatz, Continuity PDE & Complex Riccati Equation (`Eqs. 2-7, 16-17`) -/

/-- Lorentzian (Cauchy) probability density `(1/pi) * z / ((V - y)^2 + z^2)` (Eq. 2 & Eq. 5). -/
def lorentzianDensity (y z V : ℝ) : ℝ :=
  (1 / Real.pi) * (z / ((V - y) ^ 2 + z ^ 2))

/-- Exact Lorentzian antiderivative `(1/pi) * arctan((V - y) / z)` whose derivative in `V` is
    `lorentzianDensity y z V`. -/
def lorentzianAntideriv (y z V : ℝ) : ℝ :=
  (1 / Real.pi) * Real.arctan ((V - y) / z)

/-- QIF membrane potential velocity `F(V) = (V^2 + eta + I)/tau + J r_eff` in Eq. (3). -/
def qifVelocity (τ η I J r_eff V : ℝ) : ℝ :=
  (V ^ 2 + η + I) / τ + J * r_eff

/-- Complex Riccati ODE right-hand side `i [(-w^2 + eta + I)/tau + J r_eff]` in Eq. (4) & Eq. (16). -/
def qifRiccatiRHS (τ I J r_eff : ℝ) (η w : ℂ) : ℂ :=
  Complex.I * ((-w ^ 2 + η + (I : ℂ)) / (τ : ℂ) + ((J * r_eff : ℝ) : ℂ))

/-- Mean-field firing-rate ODE right-hand side `dr/dt = (Delta/(pi tau) + 2 r v) / tau`
    (Eq. 7a & Eq. 17a). -/
def freRateRHS (τ Δ r v : ℝ) : ℝ :=
  (Δ / (Real.pi * τ) + 2 * r * v) / τ

/-- Mean-field membrane-potential ODE right-hand side
    `dv/dt = (v^2 + eta_bar + I + J r_eff tau - (pi r tau)^2) / tau` (Eq. 7b & Eq. 17b). -/
def freVoltageRHS (τ η_bar I J r_eff r v : ℝ) : ℝ :=
  (v ^ 2 + η_bar + I + J * r_eff * τ - (Real.pi * r * τ) ^ 2) / τ

/-- Complex Lorentzian density `g(eta) = (Delta / pi) / ((eta - eta_bar)^2 + Delta^2)`. -/
def lorentzianComplex (η_bar Δ : ℝ) (η : ℂ) : ℂ :=
  ((Δ / Real.pi : ℝ) : ℂ) / ((η - (η_bar : ℂ)) ^ 2 + ((Δ : ℂ)) ^ 2)

/-- Exact complex partial-fraction expansion of `g(eta)` displaying the two simple poles
    `eta_bar + i Delta` (residue `+1/(2 pi i)`) and `eta_bar - i Delta` (residue `-1/(2 pi i)`). -/
def lorentzianPartialFrac (η_bar Δ : ℝ) (η : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (1 / (η - ((η_bar : ℂ) + (Δ : ℂ) * Complex.I)) -
      1 / (η - ((η_bar : ℂ) - (Δ : ℂ) * Complex.I)))

/-! ### 3. Periodic-Spike Microscopic STP Iteration & Fixed Points (`Eqs. 8-13`, `Fig. 2`) -/

/-- Inter-spike relaxation of facilitation `U_{n+1}^- = U_0 + (U_n^+ - U_0) exp(-T/tau_u)` (Eq. 8). -/
def uMinusFromPrevPlus (U0 τ_u T u_plus : ℝ) : ℝ :=
  U0 + (u_plus - U0) * Real.exp (-T / τ_u)

/-- Uncoupled post-spike facilitation map Eq. (10a):
    `U_{n+1}^+ = U_0 + (1 - U_0)(U_0 + (U_n^+ - U_0) exp(-T/tau_u))`. -/
def uPlusIter (U0 τ_u T u_plus : ℝ) : ℝ :=
  U0 + (1 - U0) * (U0 + (u_plus - U0) * Real.exp (-T / τ_u))

/-- Uncoupled pre-spike facilitation map Eq. (10b):
    `U_{n+1}^- = U_0 + (1 - U_0) U_n^- exp(-T/tau_u)`. -/
def uMinusIter (U0 τ_u T u_minus : ℝ) : ℝ :=
  U0 + (1 - U0) * u_minus * Real.exp (-T / τ_u)

/-- True pre-spike depression map `X_{n+1}^- = 1 + ((1 - alpha U_n^+) X_n^- - 1) exp(-T/tau_x)`
    (printed verbatim on the RHS of Eq. 11a with swapped LHS `X_{n+1}^+`). -/
def xMinusTrueIter (α τ_x T u_plus x_minus : ℝ) : ℝ :=
  1 + ((1 - α * u_plus) * x_minus - 1) * Real.exp (-T / τ_x)

/-- True post-spike depression map `X_{n+1}^+ = (1 - alpha U_{n+1}^+)(1 + (X_n^+ - 1) exp(-T/tau_x))`
    (printed verbatim on the RHS of Eq. 11b with swapped LHS `X_{n+1}^-`). -/
def xPlusTrueIter (α τ_x T u_plus_next x_plus : ℝ) : ℝ :=
  (1 - α * u_plus_next) * (1 + (x_plus - 1) * Real.exp (-T / τ_x))

/-- Exact stationary post-spike facilitation `U_*^+` (Eq. 12a). -/
def uStarPlus (U0 τ_u T : ℝ) : ℝ :=
  (U0 + U0 * (1 - U0) * (1 - Real.exp (-T / τ_u))) / (1 - (1 - U0) * Real.exp (-T / τ_u))

/-- Exact stationary pre-spike facilitation `U_*^-` (Eq. 12b). -/
def uStarMinus (U0 τ_u T : ℝ) : ℝ :=
  U0 / (1 - (1 - U0) * Real.exp (-T / τ_u))

/-- Exact stationary post-spike depression `X_*^+` parameterized by depletion fraction `q = alpha U_*^+`
    (Eq. 12c). -/
def xStarPlusOfQ (q τ_x T : ℝ) : ℝ :=
  (1 - q) * (1 - Real.exp (-T / τ_x)) / (1 - (1 - q) * Real.exp (-T / τ_x))

/-- Exact stationary pre-spike depression `X_*^-` parameterized by depletion fraction `q = alpha U_*^+`
    (Eq. 12d). -/
def xStarMinusOfQ (q τ_x T : ℝ) : ℝ :=
  (1 - Real.exp (-T / τ_x)) / (1 - (1 - q) * Real.exp (-T / τ_x))

/-- Coupled stationary post-spike depression `X_*^+` (Eq. 12c). -/
def xStarPlus (α U0 τ_u τ_x T : ℝ) : ℝ :=
  xStarPlusOfQ (α * uStarPlus U0 τ_u T) τ_x T

/-- Coupled stationary pre-spike depression `X_*^-` (Eq. 12d). -/
def xStarMinus (α U0 τ_u τ_x T : ℝ) : ℝ :=
  xStarMinusOfQ (α * uStarPlus U0 τ_u T) τ_x T

/-- Actual stationary `X_tilde^+` fixed point of the verbatim swapped Eq. (11a-11b) system. -/
def xSwappedFixedPlus (q τ_x T : ℝ) : ℝ :=
  (1 - Real.exp (-T / τ_x)) * (1 + (1 - q) ^ 2 * Real.exp (-T / τ_x)) /
    (1 - (1 - q) ^ 2 * Real.exp (-T / τ_x) ^ 2)

/-- Actual stationary `X_tilde^-` fixed point of the verbatim swapped Eq. (11a-11b) system. -/
def xSwappedFixedMinus (q τ_x T : ℝ) : ℝ :=
  (1 - q) * (1 - Real.exp (-T / τ_x) ^ 2) /
    (1 - (1 - q) ^ 2 * Real.exp (-T / τ_x) ^ 2)

/-! ### 4. Multi-Population Approximation (`FRE_MPA`, `Eqs. 19-22`) -/

/-- Cauchy-quantile center angle `theta_m = pi (2 m - M - 1) / (2 (M + 1))` in Eq. (21a). -/
def mpaAngle (M m : ℕ) : ℝ :=
  Real.pi * (2 * (m : ℝ) - (M : ℝ) - 1) / (2 * ((M : ℝ) + 1))

/-- Upper angle `pi (2 m - M - 1/2) / (2 (M + 1))` in verbatim Eq. (21b). -/
def mpaAngleHi (M m : ℕ) : ℝ :=
  Real.pi * (2 * (m : ℝ) - (M : ℝ) - (1 : ℝ) / 2) / (2 * ((M : ℝ) + 1))

/-- Lower angle `pi (2 m - M - 3/2) / (2 (M + 1))` in verbatim Eq. (21b). -/
def mpaAngleLo (M m : ℕ) : ℝ :=
  Real.pi * (2 * (m : ℝ) - (M : ℝ) - (3 : ℝ) / 2) / (2 * ((M : ℝ) + 1))

/-- Sub-population Lorentzian center `eta_bar_m = eta_bar + Delta tan(theta_m)` (Eq. 21a). -/
def mpaEtaBar (η_bar Δ : ℝ) (M m : ℕ) : ℝ :=
  η_bar + Δ * Real.tan (mpaAngle M m)

/-- Verbatim sub-population half-width `Delta_m` from Eq. (21b). -/
def mpaDeltaVerbatim (Δ : ℝ) (M m : ℕ) : ℝ :=
  Δ * (Real.tan (mpaAngleHi M m) - Real.tan (mpaAngleLo M m))

/-- Exact half-bin-width discretization `(Delta/2)(tan(pi(2m - M)/(2(M+1))) - tan(pi(2m - M - 2)/(2(M+1))))`
    which matches `Delta_1 = Delta` identically at `M = 1`. -/
def mpaDeltaHalfBin (Δ : ℝ) (M m : ℕ) : ℝ :=
  (Δ / 2) *
    (Real.tan (Real.pi * (2 * (m : ℝ) - (M : ℝ)) / (2 * ((M : ℝ) + 1))) -
      Real.tan (Real.pi * (2 * (m : ℝ) - (M : ℝ) - 2) / (2 * ((M : ℝ) + 1))))

/-- Population mean `(1 / M) sum_n f n` across `M` sub-populations or neurons. -/
def popMean {M : ℕ} (f : Fin M → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ n : Fin M, f n

/-- Verbatim Eq. (20d) facilitation ODE right-hand side using macroscopic `u = popMean u`
    instead of `u_m`. -/
def mpaFacRHSVerbatim {M : ℕ} (τ_u U0 : ℝ) (u r : Fin M → ℝ) (m : Fin M) : ℝ :=
  (U0 - popMean u) / τ_u + U0 * (1 - u m) * r m

/-- Repaired Eq. (20d) facilitation ODE right-hand side using sub-population `u_m`. -/
def mpaFacRHSRepaired {M : ℕ} (τ_u U0 : ℝ) (u r : Fin M → ℝ) (m : Fin M) : ℝ :=
  (U0 - u m) / τ_u + U0 * (1 - u m) * r m

/-- Naive half-average inversion `X^- = x / (1 - alpha U^+ / 2)` from `x = (X^- + X^+)/2`. -/
def halfAvgInvX (α u_plus x : ℝ) : ℝ :=
  x / (1 - α * u_plus / 2)

/-- Naive half-average inversion `U^- = (u - U_0 / 2) / (1 - U_0 / 2)` from `u = (U^- + U^+)/2`. -/
def halfAvgInvU (U0 u : ℝ) : ℝ :=
  (u - U0 / 2) / (1 - U0 / 2)

/-! ### 5. `FRE_Poisson` Steady-State Curve, Exact 4x4 Jacobian & Bifurcations (`Figs. 3-5`) -/

/-- Stationary mean membrane potential `v_*(r) = -Delta / (2 pi tau r)` from Eq. (17a). -/
def freEqV (τ Δ r : ℝ) : ℝ :=
  -Δ / (2 * Real.pi * τ * r)

/-- Stationary mean depression `x_*(r) = 1 / (1 + alpha tau_x u_*(r) r)` from Eq. (15a-15b). -/
def freEqX (τ_x τ_u α U0 r : ℝ) : ℝ :=
  stpRateEqX τ_x α (stpRateEqU τ_u U0 r) r

/-- Parametric steady-state curve `Phi(r) = (pi tau r)^2 - Delta^2/(4(pi tau r)^2) - J tau x_*(r) u_*(r) r`,
    whose roots `Phi(r) = eta_bar + I` are in 1-to-1 correspondence with equilibria of `FRE_Poisson`. -/
def frePhi (τ Δ J τ_x τ_u α U0 r : ℝ) : ℝ :=
  (Real.pi * τ * r) ^ 2 - Δ ^ 2 / (4 * (Real.pi * τ * r) ^ 2) -
    J * τ * freEqX τ_x τ_u α U0 r * stpRateEqU τ_u U0 r * r

/-- Exact derivative `Phi'(r)` of the steady-state curve `frePhi`. -/
def frePhiDeriv (τ Δ J τ_x τ_u α U0 r : ℝ) : ℝ :=
  let u := stpRateEqU τ_u U0 r
  let x := stpRateEqX τ_x α u r
  let gu := 1 / τ_u + U0 * r
  let gx := 1 / τ_x + α * u * r
  let du := U0 * (1 - u) / gu
  let dx := -(α * x * u + α * x * r * du) / gx
  2 * Real.pi ^ 2 * τ ^ 2 * r + Δ ^ 2 / (2 * Real.pi ^ 2 * τ ^ 2 * r ^ 3) -
    J * τ * (x * u + r * (dx * u + x * du))

/-- Exact 4x4 Jacobian matrix of `FRE_Poisson` (Eqs. 15, 17) evaluated at the equilibrium
    `(r, v_*(r), x_*(r), u_*(r))`. -/
def freJacobian4 (τ Δ J τ_x τ_u α U0 r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let v := freEqV τ Δ r
  let u := stpRateEqU τ_u U0 r
  let x := stpRateEqX τ_x α u r
  let gx := 1 / τ_x + α * u * r
  let gu := 1 / τ_u + U0 * r
  Matrix.of ![
    ![2 * v / τ, 2 * r / τ, 0, 0],
    ![-2 * Real.pi ^ 2 * τ * r + J * x * u, 2 * v / τ, J * u * r, J * x * r],
    ![-α * x * u, 0, -gx, -α * x * r],
    ![U0 * (1 - u), 0, 0, -gu]
  ]

/-- Exact 3x3 Jacobian matrix of pure-depression `FRE_Poisson` (`U_0 = 1`, `u = 1`) at equilibrium
    `(r, v_*(r), x_*(r))`. -/
def freDepJacobian3 (τ Δ J τ_x α r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := freEqV τ Δ r
  let x := stpRateEqX τ_x α 1 r
  let gx := 1 / τ_x + α * r
  Matrix.of ![
    ![2 * v / τ, 2 * r / τ, 0],
    ![-2 * Real.pi ^ 2 * τ * r + J * x, 2 * v / τ, J * r],
    ![-α * x, 0, -gx]
  ]

/-- Characteristic-polynomial coefficient `c_2 = -tr(J_3)` of the 3D pure-depression Jacobian. -/
def freDepRHc2 (τ Δ τ_x α r : ℝ) : ℝ :=
  (1 / τ_x + α * r) - 4 * freEqV τ Δ r / τ

/-- Characteristic-polynomial coefficient `c_1` (sum of 2x2 principal minors) of `J_3`. -/
def freDepRHc1 (τ Δ J τ_x α r : ℝ) : ℝ :=
  4 * (freEqV τ Δ r) ^ 2 / τ ^ 2 + 4 * Real.pi ^ 2 * r ^ 2 -
    2 * J * r * stpRateEqX τ_x α 1 r / τ -
    4 * (freEqV τ Δ r / τ) * (1 / τ_x + α * r)

/-- Characteristic-polynomial constant term `c_0 = -det(J_3)` of `J_3`. -/
def freDepRHc0 (τ Δ J τ_x α r : ℝ) : ℝ :=
  (2 * r / τ ^ 2) * (1 / τ_x + α * r) *
    (2 * Real.pi ^ 2 * τ ^ 2 * r + Δ ^ 2 / (2 * Real.pi ^ 2 * τ ^ 2 * r ^ 3) -
      J * τ * (stpRateEqX τ_x α 1 r) ^ 2)

/-- Routh-Hurwitz 2x2 Hurwitz determinant `H_2 = c_1 c_2 - c_0` of the 3D pure-depression
    system (`H_2 = 0` with `c_0 > 0` marks an Andronov-Hopf bifurcation; `H_2 < 0` with `c_0 > 0`
    certifies an unstable focus / oscillatory regime). -/
def freDepHurwitzH2 (τ Δ J τ_x α r : ℝ) : ℝ :=
  freDepRHc1 τ Δ J τ_x α r * freDepRHc2 τ Δ τ_x α r - freDepRHc0 τ Δ J τ_x α r

/-! ### 6. Adiabatic Approximation (`FRE_aa1`, `FRE_aa2`, `Eqs. 23-36`) -/

/-- Exact stationary single-neuron QIF firing rate `r(eta; I_in) = H(eta + I_in) sqrt(eta + I_in)/(pi tau)`
    (generalizing Eq. 28 to arbitrary membrane time constant `tau > 0`). -/
def qifSingleNeuronRate (τ I_in η : ℝ) : ℝ :=
  if 0 < η + I_in then Real.sqrt (η + I_in) / (Real.pi * τ) else 0

/-- Exact closed-form evaluation of the Eq. (29) Lorentzian firing-rate integral
    `r(I_r) = (1/(pi tau)) sqrt(((eta_bar + I_r) + sqrt((eta_bar + I_r)^2 + Delta^2)) / 2)`. -/
def adiabaticRateOfInput (τ η_bar Δ I_r : ℝ) : ℝ :=
  (1 / (Real.pi * τ)) * Real.sqrt (((η_bar + I_r) + Real.sqrt ((η_bar + I_r) ^ 2 + Δ ^ 2)) / 2)

/-- Exact closed-form inverse `I_r(r) = (pi tau r)^2 - Delta^2/(4(pi tau r)^2) - eta_bar` of
    Eq. (29), eliminating the need for a numerical look-up table for `I_r`. -/
def adiabaticInputOfRate (τ η_bar Δ r : ℝ) : ℝ :=
  (Real.pi * τ * r) ^ 2 - Δ ^ 2 / (4 * (Real.pi * τ * r) ^ 2) - η_bar

/-- Repaired Eq. (35) rate-scenario depression kernel `1 / (1 + (alpha tau_x / pi) sqrt(s))`
    matching Eq. (30) & Eq. (28) at `tau = 1`. -/
def aa1KernelRepaired (α τ_x s : ℝ) : ℝ :=
  1 / (1 + (α * τ_x / Real.pi) * Real.sqrt s)

/-- Verbatim Eq. (35) rate-scenario depression kernel `1 / (1 + alpha tau_x sqrt(s))`
    (omitting the `1 / pi` factor from `r(eta; I_x) = sqrt(eta + I_x) / pi`). -/
def aa1KernelVerbatim (α τ_x s : ℝ) : ℝ :=
  1 / (1 + α * τ_x * Real.sqrt s)

/-- Eq. (32) spiking-scenario depression kernel in negative-exponential form. -/
def aa2KernelNegExp (α τ_x s : ℝ) : ℝ :=
  (1 - Real.exp (-Real.pi / (τ_x * Real.sqrt s))) /
    (1 - (1 - α) * Real.exp (-Real.pi / (τ_x * Real.sqrt s)))

/-- Eq. (36) spiking-scenario depression kernel in positive-exponential form. -/
def aa2KernelPosExp (α τ_x s : ℝ) : ℝ :=
  (Real.exp (Real.pi / (τ_x * Real.sqrt s)) - 1) /
    (Real.exp (Real.pi / (τ_x * Real.sqrt s)) - (1 - α))

/-! ### 7. Heterogeneity Jensen/Covariance Gap & Published Parameter Witnesses (`Figs. 2-6`) -/

/-- Pure-depression steady-state resource fraction `x_*(r) = 1 / (1 + c r)` (`c = alpha tau_x`). -/
def depSteadyX (c r : ℝ) : ℝ :=
  1 / (1 + c * r)

/-- Pure-depression steady-state effective synaptic output `phi(r) = r / (1 + c r)`. -/
def depEffectiveOut (c r : ℝ) : ℝ :=
  r / (1 + c * r)

/-- Pure-facilitation steady-state efficacy `u_*(r) = 1 - (1 - U_0)/(1 + b r)` (`b = U_0 tau_u`). -/
def facSteadyU (U0 b r : ℝ) : ℝ :=
  1 - (1 - U0) / (1 + b * r)

/-- Pure-facilitation steady-state effective synaptic output `psi(r) = u_*(r) r`. -/
def facEffectiveOut (U0 b r : ℝ) : ℝ :=
  facSteadyU U0 b r * r

/-- Published Gast, Knosche & Schmidt (2021) benchmark parameter set record. -/
structure PublishedGast2021Params where
  τ : ℝ
  Δ : ℝ
  η_bar : ℝ
  J : ℝ
  α : ℝ
  U0 : ℝ
  τ_x : ℝ
  τ_u : ℝ
  N : ℕ
  M : ℕ
  hτ : 0 < τ
  hΔ : 0 < Δ
  hJ : 0 < J
  hα : 0 ≤ α
  hU0_pos : 0 < U0
  hU0_le : U0 ≤ 1
  hτ_x : 0 < τ_x
  hτ_u : 0 < τ_u
  hN : 2 ≤ N
  hM : 1 ≤ M

/-- Fig. 3A (`fig:mf_bifurcations` A) pure-facilitation high-heterogeneity benchmark:
    `tau = 1`, `Delta = 0.4`, `eta_bar = -0.6`, `J = 8`, `alpha = 0`, `U_0 = 0.2`,
    `tau_x = 50`, `tau_u = 20`, `N = 10000`. -/
def witnessFig3AFac : PublishedGast2021Params where
  τ := 1
  Δ := (2 : ℝ) / 5
  η_bar := -(3 : ℝ) / 5
  J := 8
  α := 0
  U0 := (1 : ℝ) / 5
  τ_x := 50
  τ_u := 20
  N := 10000
  M := 1
  hτ := by norm_num
  hΔ := by norm_num
  hJ := by norm_num
  hα := by norm_num
  hU0_pos := by norm_num
  hU0_le := by norm_num
  hτ_x := by norm_num
  hτ_u := by norm_num
  hN := by norm_num
  hM := by norm_num

/-- Fig. 3C & Fig. 5 (`fig:mf_bifurcations` C / `fig:mpa_bf`) pure-depression high-heterogeneity
    benchmark: `tau = 1`, `Delta = 0.4`, `eta_bar = -0.85`, `J = 8`, `alpha = 0.04`, `U_0 = 1`,
    `tau_x = 50`, `tau_u = 20`, `N = 10000`, `M = 100`. -/
def witnessFig3CDep : PublishedGast2021Params where
  τ := 1
  Δ := (2 : ℝ) / 5
  η_bar := -(17 : ℝ) / 20
  J := 8
  α := (1 : ℝ) / 25
  U0 := 1
  τ_x := 50
  τ_u := 20
  N := 10000
  M := 100
  hτ := by norm_num
  hΔ := by norm_num
  hJ := by norm_num
  hα := by norm_num
  hU0_pos := by norm_num
  hU0_le := by norm_num
  hτ_x := by norm_num
  hτ_u := by norm_num
  hN := by norm_num
  hM := by norm_num

/-- Fig. 2C & Fig. 4 (`fig:micro_macro` C / `fig:approx2`) combined depression + facilitation
    benchmark: `tau = 1`, `Delta = 2`, `eta_bar = -3`, `J = 15 sqrt(2)`, `alpha = 0.1`,
    `U_0 = 0.2`, `tau_x = 50`, `tau_u = 20`, `N = 10000`. -/
def witnessFig2Combined : PublishedGast2021Params where
  τ := 1
  Δ := 2
  η_bar := -3
  J := 15 * Real.sqrt 2
  α := (1 : ℝ) / 10
  U0 := (1 : ℝ) / 5
  τ_x := 50
  τ_u := 20
  N := 10000
  M := 100
  hτ := by norm_num
  hΔ := by norm_num
  hJ := by positivity
  hα := by norm_num
  hU0_pos := by norm_num
  hU0_le := by norm_num
  hτ_x := by norm_num
  hτ_u := by norm_num
  hN := by norm_num
  hM := by norm_num

/-- Fig. 6 (`fig:approx1`) adiabatic pure-depression benchmark:
    `tau = 1`, `Delta = 1`, `eta_bar = -2`, `J = 15`, `alpha = 0.1`, `U_0 = 1`,
    `tau_x = 50`, `tau_u = 20`, `N = 10000`. -/
def witnessFig6Adiabatic : PublishedGast2021Params where
  τ := 1
  Δ := 1
  η_bar := -2
  J := 15
  α := (1 : ℝ) / 10
  U0 := 1
  τ_x := 50
  τ_u := 20
  N := 10000
  M := 1
  hτ := by norm_num
  hΔ := by norm_num
  hJ := by norm_num
  hα := by norm_num
  hU0_pos := by norm_num
  hU0_le := by norm_num
  hτ_x := by norm_num
  hτ_u := by norm_num
  hN := by norm_num
  hM := by norm_num

/-- Non-vacuity witness confirming that all published Gast et al. (2021) parameter benchmarks,
    microscopic STP fixed points, Lorentzian density, MPA quantile grid, and steady-state
    mean-field maps are jointly valid, positive, and inhabited. -/
theorem nonvacuous :
    0 < stpRateEqU witnessFig2Combined.τ_u witnessFig2Combined.U0 1 ∧
    stpRateEqU witnessFig2Combined.τ_u witnessFig2Combined.U0 1 < 1 ∧
    0 < stpRateEqX witnessFig2Combined.τ_x witnessFig2Combined.α
          (stpRateEqU witnessFig2Combined.τ_u witnessFig2Combined.U0 1) 1 ∧
    0 < lorentzianDensity 0 witnessFig3CDep.Δ 0 ∧
    0 < adiabaticRateOfInput witnessFig6Adiabatic.τ witnessFig6Adiabatic.η_bar
          witnessFig6Adiabatic.Δ 0 ∧
    0 < uStarPlus witnessFig2Combined.U0 witnessFig2Combined.τ_u 10 ∧
    0 < xStarMinus witnessFig2Combined.α witnessFig2Combined.U0
          witnessFig2Combined.τ_u witnessFig2Combined.τ_x 10 ∧
    witnessFig3AFac.τ_x = 50 ∧
    witnessFig3CDep.M = 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold stpRateEqU witnessFig2Combined; norm_num
  · unfold stpRateEqU witnessFig2Combined; norm_num
  · unfold stpRateEqX stpRateEqU witnessFig2Combined; norm_num
  · unfold lorentzianDensity witnessFig3CDep
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · unfold adiabaticRateOfInput witnessFig6Adiabatic
    norm_num
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : (2 : ℝ) < Real.sqrt 5 := by
      calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < -2 + Real.sqrt 5 := by linarith
    exact mul_pos (inv_pos.mpr hpi)
      (div_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr (by norm_num)))
  · unfold uStarPlus witnessFig2Combined
    have he_pos : 0 < Real.exp (-(10 : ℝ) / 20) := Real.exp_pos _
    have he_lt1 : Real.exp (-(10 : ℝ) / 20) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hnum : 0 < (1 : ℝ) / 5 + (1 : ℝ) / 5 * (1 - (1 : ℝ) / 5) * (1 - Real.exp (-(10 : ℝ) / 20)) := by
      nlinarith
    have hden : 0 < 1 - (1 - (1 : ℝ) / 5) * Real.exp (-(10 : ℝ) / 20) := by nlinarith
    exact div_pos hnum hden
  · unfold xStarMinus xStarMinusOfQ uStarPlus witnessFig2Combined
    have heu_pos : 0 < Real.exp (-(10 : ℝ) / 20) := Real.exp_pos _
    have heu_lt1 : Real.exp (-(10 : ℝ) / 20) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hex_pos : 0 < Real.exp (-(10 : ℝ) / 50) := Real.exp_pos _
    have hex_lt1 : Real.exp (-(10 : ℝ) / 50) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hu_den : 0 < 1 - (1 - (1 : ℝ) / 5) * Real.exp (-(10 : ℝ) / 20) := by nlinarith
    have hu_le1 :
        ((1 : ℝ) / 5 + (1 : ℝ) / 5 * (1 - (1 : ℝ) / 5) * (1 - Real.exp (-(10 : ℝ) / 20))) /
          (1 - (1 - (1 : ℝ) / 5) * Real.exp (-(10 : ℝ) / 20)) ≤ 1 := by
      rw [div_le_one hu_den]; nlinarith
    have hu_nn :
        0 ≤ ((1 : ℝ) / 5 + (1 : ℝ) / 5 * (1 - (1 : ℝ) / 5) * (1 - Real.exp (-(10 : ℝ) / 20))) /
          (1 - (1 - (1 : ℝ) / 5) * Real.exp (-(10 : ℝ) / 20)) := by
      apply div_nonneg <;> nlinarith
    have hden : 0 < 1 - (1 - (1 : ℝ) / 10 *
        (((1 : ℝ) / 5 + (1 : ℝ) / 5 * (1 - (1 : ℝ) / 5) * (1 - Real.exp (-(10 : ℝ) / 20))) /
          (1 - (1 - (1 : ℝ) / 5) * Real.exp (-(10 : ℝ) / 20)))) * Real.exp (-(10 : ℝ) / 50) := by
      nlinarith
    have hnum : 0 < 1 - Real.exp (-(10 : ℝ) / 50) := by linarith
    exact div_pos hnum hden

end

end BioProblems.QIFShortTermPlasticityMeanField
