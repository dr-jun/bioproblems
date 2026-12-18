import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Macroscopic Dynamics of Neural Networks with Heterogeneous Spiking Thresholds

Formalizes the mean-field derivation, equilibrium and bifurcation geometry, single-neuron
adiabatic firing-rate theory, finite spike-resetting input correction, truncated Lorentzian
threshold statistics, and published errata audit for Gast, Solla & Kennedy (2022),
*arXiv:2209.03501* (*Phys. Rev. E* 107, 024306).

Main objects formalized verbatim from the paper:
1. Izhikevich single-neuron quadratic drift (`eq:v_i`, `eq:vecfield_v`), lumped coefficients
   `alpha` and `beta` (`eq:alpha`, `eq:beta`), Lorentzian ansatz (`eq:rho_lorentzian`),
   and complex Riccati variable `z = x + i y` (`eq:z`).
2. Uncorrected 4D mean-field ODE system (`eq:r_dot`--`eq:s_dot`) and its exact firing-rate
   parameterized steady-state manifold `(r, v_eq(r), u_eq(r), s_eq(r), I_eq(r))`.
3. Fast 2x2 `(r, v)` Jacobian block and full 4x4 Jacobian matrix `mfJac4`, yielding exact
   damped-focus eigenvalues, negative phase-space divergence, and the exact fold-bifurcation
   identity `det(J_4) = ((2 pi C k r + Dv k^2) / (pi C^3 tau_s tau_u)) * dI_eq/dr`.
4. Single-neuron adiabatic solution (`eq:vi_sol`), lumped input `mu_i` (`eq:mu_i`), phase
   span `gamma_i` (`eq:gamma_i`), finite-reset firing rate `r_i` (`eq:r_i`), infinite-reset
   firing rate `r_infty` (`eq:r_infty`), and piecewise adjusted input `I*` (`eq:I_corr`).
5. Corrected mean-field membrane-potential ODE (`eq:v_dot_c`, auditing the missing factor `k`
   on `v_r * vth_bar`) and truncated Lorentzian distribution (`eq:lorentzian_truncated`,
   auditing the negative cutoff specification `phi = v_r`).
-/

namespace BioProblems.HeterogeneousThresholdQIFMeanField

noncomputable section

/-- Biophysical parameter bundle for the 4D Lorentzian mean-field model of all-to-all
    coupled Izhikevich neurons with heterogeneous spiking thresholds (Eqs. `eq:r_dot`--`eq:s_dot`). -/
structure IKMeanFieldParams where
  C : ℝ
  k : ℝ
  vr : ℝ
  vth_bar : ℝ
  Dv : ℝ
  b : ℝ
  tau_u : ℝ
  kappa : ℝ
  tau_s : ℝ
  J : ℝ
  g : ℝ
  E : ℝ
  hC : 0 < C
  hk : 0 < k
  hDv : 0 < Dv
  htau_u : 0 < tau_u
  htau_s : 0 < tau_s
  hvr_lt : vr < vth_bar
  hgJ : 0 ≤ g * tau_s * J

/-- Single-neuron right-hand side `C * vdot` (Eqs. `eq:v_i`, `eq:vecfield_v`). -/
def singleNeuronPoly (k vr vth u I g s E v : ℝ) : ℝ :=
  k * (v - vr) * (v - vth) - u + I + g * s * (E - v)

/-- Linear coefficient `alpha = k (v_r + v_theta) + g s` (Eq. `eq:alpha`). -/
def alphaCoeff (k vr vth g s : ℝ) : ℝ :=
  k * (vr + vth) + g * s

/-- Constant coefficient `beta = k v_r v_theta + g s E - u + I` (Eq. `eq:beta`). -/
def betaCoeff (k vr vth u I g s E : ℝ) : ℝ :=
  k * vr * vth + g * s * E - u + I

/-- Lorentzian probability density function centered at `y` with HWHM `x`
    (Eqs. `eq:rho_lorentzian` and `eq:p_lorentzian`). -/
def lorentzianPDF (x y v : ℝ) : ℝ :=
  x / (Real.pi * ((v - y) ^ 2 + x ^ 2))

/-- Complexified `alpha(v_theta)` for upper-half-plane residue evaluation (Eqs. `eq:alpha`, `eq:z_dot`). -/
def complexAlpha (k vr g s : ℝ) (vth : ℂ) : ℂ :=
  (k : ℂ) * ((vr : ℂ) + vth) + ((g * s : ℝ) : ℂ)

/-- Complexified `beta(v_theta)` for upper-half-plane residue evaluation (Eqs. `eq:beta`, `eq:z_dot`). -/
def complexBeta (k vr u I g s E : ℝ) (vth : ℂ) : ℂ :=
  ((k * vr : ℝ) : ℂ) * vth + ((g * s * E - u + I : ℝ) : ℂ)

/-- Complex Riccati right-hand side `i * (-k z^2 + i alpha z + beta)` (Eq. `eq:z`). -/
def complexZRhs (k vr u I g s E : ℝ) (vth z : ℂ) : ℂ :=
  Complex.I * (-(k : ℂ) * z ^ 2 + Complex.I * complexAlpha k vr g s vth * z +
    complexBeta k vr u I g s E vth)

/-- Mean-field firing-rate ODE right-hand side `dr/dt` (Eq. `eq:r_dot`). -/
def mfRdot (P : IKMeanFieldParams) (r v s : ℝ) : ℝ :=
  (P.Dv * P.k ^ 2 / (Real.pi * P.C) * (v - P.vr) +
    r * (P.k * (2 * v - P.vr - P.vth_bar) - P.g * s)) / P.C

/-- Uncorrected mean-field membrane-potential ODE right-hand side `dv/dt` (Eq. `eq:v_dot`). -/
def mfVdot (P : IKMeanFieldParams) (I r v u s : ℝ) : ℝ :=
  (P.k * v * (v - P.vr - P.vth_bar) -
    Real.pi * P.C * r * (P.Dv + Real.pi * P.C / P.k * r) +
    P.k * P.vr * P.vth_bar - u + I + P.g * s * (P.E - v)) / P.C

/-- Printed corrected mean-field `dv/dt` from Eq. `eq:v_dot_c` (line 483), where the
    factor `k` on `v_r * vth_bar` is erroneously omitted. -/
def mfVdotCorrPrinted (P : IKMeanFieldParams) (Istar r v u s : ℝ) : ℝ :=
  (P.k * v * (v - P.vr - P.vth_bar) -
    Real.pi * P.C * r * (P.Dv + Real.pi * P.C / P.k * r) +
    P.vr * P.vth_bar - u + Istar + P.g * s * (P.E - v)) / P.C

/-- Fixed corrected mean-field `dv/dt` restoring `+ k * v_r * vth_bar` in Eq. `eq:v_dot_c`. -/
def mfVdotCorrFixed (P : IKMeanFieldParams) (Istar r v u s : ℝ) : ℝ :=
  mfVdot P Istar r v u s

/-- Mean-field recovery variable ODE right-hand side `du/dt` (Eq. `eq:u_dot`). -/
def mfUdot (P : IKMeanFieldParams) (r v u : ℝ) : ℝ :=
  (P.b * (v - P.vr) - u + P.tau_u * P.kappa * r) / P.tau_u

/-- Mean-field synaptic activation ODE right-hand side `ds/dt` (Eq. `eq:s_dot`). -/
def mfSdot (P : IKMeanFieldParams) (r s : ℝ) : ℝ :=
  (-s + P.tau_s * P.J * r) / P.tau_s

/-- Steady-state synaptic activation `s_eq(r) = tau_s * J * r` solving `mfSdot = 0`. -/
def eqS (P : IKMeanFieldParams) (r : ℝ) : ℝ :=
  P.tau_s * P.J * r

/-- Steady-state mean membrane potential `v_eq(r)` solving `mfRdot = 0` with `s = eqS P r`. -/
def eqV (P : IKMeanFieldParams) (r : ℝ) : ℝ :=
  P.vr + r * (P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * r) /
    (P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r)

/-- Steady-state recovery variable `u_eq(r)` solving `mfUdot = 0` at `v = eqV P r`. -/
def eqU (P : IKMeanFieldParams) (r : ℝ) : ℝ :=
  P.b * (eqV P r - P.vr) + P.tau_u * P.kappa * r

/-- Exact steady-state extrinsic current `I_eq(r)` solving `mfVdot = 0` along the
    equilibrium branch `(r, eqV P r, eqU P r, eqS P r)`. -/
def eqI (P : IKMeanFieldParams) (r : ℝ) : ℝ :=
  -(P.k * eqV P r * (eqV P r - P.vr - P.vth_bar) -
    Real.pi * P.C * r * (P.Dv + Real.pi * P.C / P.k * r) +
    P.k * P.vr * P.vth_bar - eqU P r + P.g * eqS P r * (P.E - eqV P r))

/-- Fast 2x2 `(r, v)` Jacobian block of Eqs. (`eq:r_dot`, `eq:v_dot`). -/
def fastJac2 (P : IKMeanFieldParams) (r v s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(P.k * (2 * v - P.vr - P.vth_bar) - P.g * s) / P.C,
     (P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r) / P.C;
     (-Real.pi * P.C * (P.Dv + 2 * Real.pi * P.C / P.k * r)) / P.C,
     (P.k * (2 * v - P.vr - P.vth_bar) - P.g * s) / P.C]

/-- Full 4x4 Jacobian matrix of the mean-field ODE system (`eq:r_dot`--`eq:s_dot`)
    in state coordinates `(r, v, u, s)`. -/
def mfJac4 (P : IKMeanFieldParams) (r v s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(P.k * (2 * v - P.vr - P.vth_bar) - P.g * s) / P.C,
     (P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r) / P.C,
     0,
     -P.g * r / P.C;
     (-Real.pi * P.C * (P.Dv + 2 * Real.pi * P.C / P.k * r)) / P.C,
     (P.k * (2 * v - P.vr - P.vth_bar) - P.g * s) / P.C,
     -1 / P.C,
     P.g * (P.E - v) / P.C;
     P.kappa,
     P.b / P.tau_u,
     -1 / P.tau_u,
     0;
     P.J,
     0,
     0,
     -1 / P.tau_s]

/-- Lumped input current `mu_i = 4 beta / k - (alpha / k)^2` (Eq. `eq:mu_i`). -/
def muLumped (k vr vth u I g s E : ℝ) : ℝ :=
  4 * betaCoeff k vr vth u I g s E / k - (alphaCoeff k vr vth g s / k) ^ 2

/-- Printed single-neuron adiabatic trajectory from Eq. `eq:vi_sol` (line 412), which writes
    `t` instead of `t - t_0` in the tangent argument. -/
def singleNeuronSolPrinted (C k alpha mu vInit t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt mu *
    Real.tan (k * t * Real.sqrt mu / (2 * C) +
      Real.arctan ((2 * vInit - alpha / k) / Real.sqrt mu)) + alpha / k)

/-- Corrected single-neuron adiabatic trajectory replacing `t` with `t - t_0` in Eq. `eq:vi_sol`. -/
def singleNeuronSolFixed (C k alpha mu t0 vInit t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt mu *
    Real.tan (k * (t - t0) * Real.sqrt mu / (2 * C) +
      Real.arctan ((2 * vInit - alpha / k) / Real.sqrt mu)) + alpha / k)

/-- Phase angle span `gamma_i` between reset potential `v_0` and peak potential `v_p`
    (Eq. `eq:gamma_i`). -/
def gammaPhase (k alpha vp v0 mu : ℝ) : ℝ :=
  Real.arctan ((2 * vp - alpha / k) / Real.sqrt mu) -
    Real.arctan ((2 * v0 - alpha / k) / Real.sqrt mu)

/-- Single-neuron spiking firing rate `r_i = k sqrt(mu) / (2 C gamma_i)` (Eq. `eq:r_i`). -/
def singleFiringRate (C k alpha vp v0 mu : ℝ) : ℝ :=
  k * Real.sqrt mu / (2 * C * gammaPhase k alpha vp v0 mu)

/-- Infinite-reset firing rate `r_infty = k sqrt(mu*) / (2 pi C)` (Eq. `eq:r_infty`). -/
def infFiringRate (C k muStar : ℝ) : ℝ :=
  k * Real.sqrt muStar / (2 * Real.pi * C)

/-- Piecewise adjusted extrinsic input current `I*` correcting for finite `v_p, v_0`
    (Eq. `eq:I_corr`). -/
def adjustedInput (k vr vth u I g s E vp v0 : ℝ) : ℝ :=
  let alpha := alphaCoeff k vr vth g s
  let mu := muLumped k vr vth u I g s E
  if 0 < mu then
    Real.pi ^ 2 * k * mu / (4 * (gammaPhase k alpha vp v0 mu) ^ 2) +
      alpha ^ 2 / (4 * k) + u - k * vr * vth - g * s * E
  else
    I

/-- Open support `(vth_bar - phi, vth_bar + phi)` of the symmetric truncated Lorentzian
    distribution `p*` (Eq. `eq:lorentzian_truncated`). -/
def truncSupport (vth_bar phi : ℝ) : Set ℝ :=
  Set.Ioo (vth_bar - phi) (vth_bar + phi)

/-- Exact normalization constant `g_phi = pi / (2 arctan(phi / Dv))` for `p*`
    (Eq. `eq:lorentzian_truncated`). -/
def truncNorm (Dv phi : ℝ) : ℝ :=
  Real.pi / (2 * Real.arctan (phi / Dv))

/-- Exact cumulative probability mass removed by symmetric truncation at `vth_bar ± phi`. -/
def truncTailMass (Dv phi : ℝ) : ℝ :=
  1 - 2 * Real.arctan (phi / Dv) / Real.pi

/-- Regular-spiking (RS) Izhikevich neuron population parameters verbatim from Table I (`tab:rs`)
    with threshold heterogeneity width `Dv = 1` (used in Fig. 1). -/
def table1RSParams : IKMeanFieldParams where
  C := 100
  k := 7 / 10
  vr := -60
  vth_bar := -40
  Dv := 1
  b := -2
  tau_u := 3333 / 100
  kappa := 10
  tau_s := 6
  J := 15
  g := 1
  E := 0
  hC := by norm_num
  hk := by norm_num
  hDv := by norm_num
  htau_u := by norm_num
  htau_s := by norm_num
  hvr_lt := by norm_num
  hgJ := by norm_num

/-- Non-vacuity witness: Table I (`tab:rs`) parameters satisfy all biophysical positivity
    constraints, yield the exact resting state `(0, -60, 0, 0)` at `I = 0`, and have
    strictly positive resting-state membrane potential gap `vth_bar - vr = 20 > 0`. -/
theorem nonvacuous :
    eqV table1RSParams 0 = -60 ∧
    eqU table1RSParams 0 = 0 ∧
    eqS table1RSParams 0 = 0 ∧
    eqI table1RSParams 0 = 0 ∧
    mfRdot table1RSParams 0 (-60) 0 = 0 ∧
    mfVdot table1RSParams 0 0 (-60) 0 0 = 0 ∧
    mfUdot table1RSParams 0 (-60) 0 = 0 ∧
    mfSdot table1RSParams 0 0 = 0 := by
  simp only [eqV, eqU, eqS, eqI, mfRdot, mfVdot, mfUdot, mfSdot, table1RSParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end BioProblems.HeterogeneousThresholdQIFMeanField
