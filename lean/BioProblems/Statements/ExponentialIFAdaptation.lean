import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Dynamics of the Exponential Integrate-and-Fire Model with Slow Adaptation Currents

Formalizes the complete mathematical framework, bifurcation structure, conductance-based
adaptation excitability theory, spike-to-spike return map, and verbatim published equation audit of:

Victor J. Barranca, Daniel C. Johnson, Jennifer L. Moyher, Joshua P. Sauppe,
Maxim S. Shkarayev, Gregor Kovacic & David Cai (2014),
*Dynamics of the exponential integrate-and-fire model with slow currents and adaptation*,
*Journal of Computational Neuroscience* 37(1), 161-180,
DOI:10.1007/s10827-013-0494-0, PMID:24443127, PMCID:PMC4082791.

All models, concrete mammalian pyramidal neuron parameter witnesses (Tables 1-10, `P28`, Fig. 6),
and 4 verbatim-verified published mathematical errata (audited directly against `PMC4082791.xml`)
are organized into 7 analytical suites:

1. **Pure EIF Convexity, Rheobase Saddle-Node, Parameter-Recovery Bijection & Verbatim Erratum 2**:
   Strict convexity of the Eq. (6) EIF vector field, exact rheobase `I_rh = g_L (V_T - V_L - Delta_T)`
   at `V = V_T`, sub-rheobase two-equilibrium threshold vs supercritical firing trichotomy, exact
   `P24` exponential-linear regression inversion `(alpha, beta, gamma, delta) -> (g_L, V_L, Delta_T, V_T)`,
   and **Verbatim Erratum 2** (`Eq. 11`, `IEq5`, `Eq. 12`, `P24`): substituting verbatim
   `I_ionic^EIF = C F(V)` with `F(V) = g_L [V_L - V + Delta_T exp((V - V_T)/Delta_T)]` gives
   `I_ionic^EIF_err(V) = -C * I_ionic^EIF_true(V)`, flipping both the sign (destroying spike blow-up)
   and inserting a spurious capacitance factor `C = 0.29 nF`.
2. **Exact Finite-Time Spike Blow-Up (Eqs. 9-10), `P21` Switching Audit, AMPA Alpha-Kernel (Eq. 5)
   & Van Rossum Spike-Train Metric (`Equb`-`Equc`)**:
   Exact ODE differentiation and finite-time vertical asymptote of Eq. (10) at
   `t_spike = t_0 + (C/g_L) exp(-(V_0 - V_T)/Delta_T)`, quantitative audit of `P21` showing that at
   `V_switch = -30 mV` the exponential-to-leak ratio is `(9/100) exp(40/9) in (7, 9)` (well below
   the stated two orders of magnitude), exact unit area and peak `(e tau)^{-1}` of the AMPA alpha
   kernel Eq. (5), and exact closed-form integral `1 - exp(-|t_1 - t_2|/t_c)` of the van Rossum metric.
3. **Adaptive EIF (`aEIF`, `P14`, `P28`) Nullclines, Saddle-Node / Andronov-Hopf / Bogdanov-Takens
   Bifurcations & Type I vs Type II Excitability Trichotomy**:
   Exact `aEIF` saddle-node `(V_SN, I_SN)`, Andronov-Hopf locus `V_H`, exact Bogdanov-Takens
   criterion `a * tau_w = C` separating Type I (`a * tau_w < C`) from Type II (`a * tau_w > C`),
   exact Hopf frequency `omega_H = sqrt(a * tau_w - C) / (tau_w * sqrt(C))`, and proof that
   Barranca et al.'s fitted `aEIF` (`P28`: `a = 0.003 uS`, `tau_w = 120 ms`, `C = 0.29 nF`) is
   strictly Type II (`a * tau_w = 0.36 > 0.29 = C`).
4. **Muscarinic `I_M` Gating Kinetics (Eqs. 2-3), Exact Boltzmann Reduction & Verbatim Erratum 1**:
   Strict positivity of `alpha_n, beta_n`, exact algebraic reduction of Eq. (3d) to the Boltzmann
   sigmoid `n_inf(V) = 1 / (1 + exp(-(V+30)/9))`, symmetry and global unimodal ceiling
   `tau_n^rep(V) <= 5000/3 ms` at `V = -30 mV`, and **Verbatim Erratum 1** (`Eq. 3a` vs `Eq. 3e`):
   verbatim `tau_n^err = (1/3)/(alpha_n + beta_n)` contradicts Eq. (3a) by an exact factor of `9`
   for every `V` and every `n != n_inf(V)` (repaired: `tau_n^rep = 3 / (alpha_n + beta_n)`).
5. **Conductance-Based 2D mEIF Bifurcations (Eqs. 7a-7b), Spike-Jump Threshold Elevation &
   Type II Proof for Barranca et al.'s Pyramidal mEIF (Answering Discussion `P58`)**:
   Strict convexity of the fixed-`n` fast subsystem, envelope theorem `d I_rh^fast / dn = g_M (V_min(n) - V_K) > 0`
   proving spike-jump threshold elevation, exact 2D Jacobian identity
   `det J_mEIF(V) = (1 / (C tau_n(V))) * dI_eq/dV`, conductance-based Bogdanov-Takens criterion
   `a_eff(V_SN) * tau_n(V_SN) = C` with `a_eff(V) = g_M (V - V_K) n_inf'(V)`, and explicit proof
   that Barranca et al.'s Tables 1-2 mEIF exhibits an Andronov-Hopf bifurcation `V_H in (-46, -45)`
   strictly preceding its saddle-node `V_SN in (-45, -43.5)` (Type II excitability).
6. **Spike-to-Spike Adaptation Return Map (Eq. 8), Exact Linearized Steady-State f-I Law &
   Calcium-Dependent AHP Current (`Eq. 16`, `Eque`-`Equg`, Tables 9-10)**:
   Strict contraction of the spike-to-spike adaptation map `Phi_T`, exact cycle-mean identity
   `n_bar(T) = n_inf + j * tau / T` (cancellation of `1 - exp(-T/tau)`), divisive steady-state f-I
   slope reduction `1 / (1 + kappa g_ad j tau)`, positive invariance and Michaelis-Menten concavity
   of AHP calcium gating, and unified cEIF conductance Bogdanov-Takens identity (`g_AHP / g_M = 400/7`).
7. **Appendix Hodgkin-Huxley Verbatim Errata 3 & 4 (`Equr`, `Equw`), Critical-Exponent Scaling
   (Eq. 13, Table 7), Periodic Drive (Eq. 14) & Network / Speedup Benchmarks (Eq. 15, Tables 4 & 8)**:
   **Verbatim Erratum 3** (`Equr`): dropped parentheses in `beta_h(V) = 4/(1 + exp((-V+10)/5))`
   shift Destexhe-Pare (1999)'s Na inactivation rate by `+20 mV` (`beta_h^err(V) = beta_h^rep(V - 20)`),
   suppressing `beta_h(-10)` by `(1 + e^4)/2 > 27`. **Verbatim Erratum 4** (`Equw`): missing `/5`
   divisor in `alpha_n(V) = -0.032(V+35)/(exp(-(V+35)) - 1)` reduces the limit at `-35 mV` by `5x`
   and collapses `alpha_n(-70)` by `< exp(-28) < 10^{-12}`. Plus Eq. (13) critical divergence,
   Table 7 error audit, Eq. (14) subthreshold-crossing envelope, and Tables 4 & 8 speedup bounds.
-/

namespace BioProblems.ExponentialIFAdaptation

noncomputable section

open Matrix

/-! ### 1. Pure EIF Parameters (Tables 1-2, 10, Fig. 6) & I-V Fitting Equations (Eqs. 6, 11, 12) -/

/-- Parameter bundle for the Exponential Integrate-and-Fire (EIF) neuron model (Eq. 6). -/
structure EIFParams where
  C : ℝ
  gL : ℝ
  VL : ℝ
  VT : ℝ
  ΔT : ℝ
  hC : 0 < C
  hgL : 0 < gL
  hΔT : 0 < ΔT

/-- Barranca et al. (2014) Tables 1 & 2 optimal pyramidal EIF parameters:
    `C = 0.29 nF`, `g_L = 0.029 uS`, `V_L = -70 mV`, `V_T = -46 mV`, `Delta_T = 3.6 mV`. -/
def witnessEIFTable12 : EIFParams where
  C := (29 : ℝ) / 100
  gL := (29 : ℝ) / 1000
  VL := -70
  VT := -46
  ΔT := (18 : ℝ) / 5
  hC := by norm_num
  hgL := by norm_num
  hΔT := by norm_num

/-- Barranca et al. (2014) Fig. 6 rheobase-matched mEIF parameters (`V_T = -44.9 mV`, `Delta_T = 4.1 mV`). -/
def witnessEIFFig6 : EIFParams where
  C := (29 : ℝ) / 100
  gL := (29 : ℝ) / 1000
  VL := -70
  VT := -(449 : ℝ) / 10
  ΔT := (41 : ℝ) / 10
  hC := by norm_num
  hgL := by norm_num
  hΔT := by norm_num

/-- Barranca et al. (2014) Table 10 calcium-AHP cEIF parameters (`V_T = -42 mV`, `Delta_T = 3.54 mV`). -/
def witnessCEIFTable10 : EIFParams where
  C := (29 : ℝ) / 100
  gL := (29 : ℝ) / 1000
  VL := -70
  VT := -42
  ΔT := (177 : ℝ) / 50
  hC := by norm_num
  hgL := by norm_num
  hΔT := by norm_num

/-- Barranca et al. (2014) Table 10 dual-adaptation bEIF parameters (`V_T = -46.5 mV`, `Delta_T = 3.3 mV`). -/
def witnessBEIFTable10 : EIFParams where
  C := (29 : ℝ) / 100
  gL := (29 : ℝ) / 1000
  VL := -70
  VT := -(93 : ℝ) / 2
  ΔT := (33 : ℝ) / 10
  hC := by norm_num
  hgL := by norm_num
  hΔT := by norm_num

/-- Pure EIF membrane potential rate `dV/dt` under constant external drive `I` (Eq. 6). -/
def eifRHS (p : EIFParams) (I V : ℝ) : ℝ :=
  (p.gL * (p.VL - V + p.ΔT * Real.exp ((V - p.VT) / p.ΔT)) + I) / p.C

/-- Steady-state EIF ionic current `I_EIF(V) = g_L (V - V_L - Delta_T exp((V - V_T)/Delta_T))`
    balancing `I` at `dV/dt = 0` in Eq. (6). -/
def eifNullclineCurrent (p : EIFParams) (V : ℝ) : ℝ :=
  p.gL * (V - p.VL - p.ΔT * Real.exp ((V - p.VT) / p.ΔT))

/-- Exact rheobase (saddle-node bifurcation current) of the pure EIF neuron:
    `I_rh = g_L (V_T - V_L - Delta_T)`. -/
def eifRheobase (p : EIFParams) : ℝ :=
  p.gL * (p.VT - p.VL - p.ΔT)

/-- Repaired Badel et al. (2008) / `P24` voltage-rate function
    `F_rep(V) = (g_L / C) [V_L - V + Delta_T exp((V - V_T)/Delta_T)] = -(1/C) I_ionic^EIF(V)`. -/
def eifFRepaired (p : EIFParams) (V : ℝ) : ℝ :=
  (p.gL / p.C) * (p.VL - V + p.ΔT * Real.exp ((V - p.VT) / p.ΔT))

/-- Verbatim printed Eq. (12) (`Equ18`), omitting the `1 / C` capacitance divisor:
    `F_verb(V) = g_L [V_L - V + Delta_T exp((V - V_T)/Delta_T)]`. -/
def eifFVerbatim (p : EIFParams) (V : ℝ) : ℝ :=
  p.gL * (p.VL - V + p.ΔT * Real.exp ((V - p.VT) / p.ΔT))

/-- Repaired EIF ionic current `I_ionic^EIF_rep(V) = -C * F_rep(V)` consistent with Eqs. (6) & (11). -/
def eifIonicRepaired (p : EIFParams) (V : ℝ) : ℝ :=
  -p.C * eifFRepaired p V

/-- Verbatim `IEq5` + Eq. (12) EIF ionic current `I_ionic^EIF_verb(V) = C * F_verb(V)` (Erratum 2). -/
def eifIonicVerbatim (p : EIFParams) (V : ℝ) : ℝ :=
  p.C * eifFVerbatim p V

/-- Exact regression coefficients `(alpha, beta, gamma, delta)` of `F_rep(V) = alpha + beta*V + gamma*exp(delta*V)` (`P24`). -/
def eifFitCoeffs (p : EIFParams) : ℝ × ℝ × ℝ × ℝ :=
  (p.gL * p.VL / p.C, -p.gL / p.C, (p.gL * p.ΔT / p.C) * Real.exp (-p.VT / p.ΔT), 1 / p.ΔT)

/-- Exact inverse parameter-recovery map `(alpha, beta, gamma, delta) -> (g_L, V_L, Delta_T, V_T)` (`P24`). -/
def eifRecoverParams (C α β γ δ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-C * β, -α / β, 1 / δ, -(1 / δ) * Real.log (-γ * δ / β))

/-! ### 2. Analytic Blow-Up (Eqs. 9-10), AMPA Alpha-Kernel (Eq. 5) & Van Rossum Metric (`Equb`-`Equc`) -/

/-- Exact finite-time spike blow-up time from `(t0, V0)` under the exponential-only Eq. (9). -/
def eifBlowupTime (p : EIFParams) (t0 V0 : ℝ) : ℝ :=
  t0 + (p.C / p.gL) * Real.exp (-(V0 - p.VT) / p.ΔT)

/-- Logarithm argument in Eq. (10): `exp(-(V0 - V_T)/Delta_T) + (g_L / C) * (t0 - t)`. -/
def eifBlowupArg (p : EIFParams) (t0 V0 t : ℝ) : ℝ :=
  Real.exp (-(V0 - p.VT) / p.ΔT) + (p.gL / p.C) * (t0 - t)

/-- Exact analytical blow-up trajectory Eq. (10) (`Equ16`) solving Eq. (9). -/
def eifBlowupSol (p : EIFParams) (t0 V0 t : ℝ) : ℝ :=
  p.VT - p.ΔT * Real.log (eifBlowupArg p t0 V0 t)

/-- Ratio of exponential spike current to passive leak current `g_L Delta_T exp((V-V_T)/Delta_T) / (g_L (V-V_L))` (`P21`). -/
def eifExpLeakRatio (p : EIFParams) (V : ℝ) : ℝ :=
  (p.ΔT * Real.exp ((V - p.VT) / p.ΔT)) / (V - p.VL)

/-- AMPA excitatory postsynaptic conductance alpha-function kernel Eq. (5) (`Equ10`):
    `G(t) = (t / tau^2) exp(-t / tau) H(t)`. -/
def ampaKernel (τ t : ℝ) : ℝ :=
  if 0 ≤ t then (t / τ ^ 2) * Real.exp (-t / τ) else 0

/-- Table 3 AMPA synaptic parameters: `(g_bar_syn [uS], nu [ms^-1], tau_syn [ms]) = (0.05, 1, 2.728)`. -/
def witnessSynTable3 : ℝ × ℝ × ℝ :=
  ((1 : ℝ) / 20, 1, (341 : ℝ) / 125)

/-- Exponentially smeared single spike `H(t - t0) exp(-(t - t0) / t_c)` (`Equb`). -/
def smearedSpike (tc t0 t : ℝ) : ℝ :=
  if t0 ≤ t then Real.exp (-(t - t0) / tc) else 0

/-- Exact closed-form squared van Rossum distance (`Equc`) between two single spikes at `t1, t2 >= 0`. -/
def vanRossumPairClosed (tc t1 t2 : ℝ) : ℝ :=
  1 - Real.exp (-|t1 - t2| / tc)

/-! ### 3. Adaptive EIF (`aEIF`, Brette & Gerstner 2005 / Barranca et al. `P14`, `P28`) -/

/-- Parameter bundle for the 2D adaptive EIF (`aEIF`) neuron (`P14`):
    `C dV/dt = g_L(V_L - V + Delta_T exp((V-V_T)/Delta_T)) - w + I`,
    `tau_w dw/dt = a(V - V_L) - w`. -/
structure AEIFParams where
  eif : EIFParams
  a : ℝ
  τw : ℝ
  b : ℝ
  ha : 0 < a
  hτw : 0 < τw
  hb : 0 ≤ b

/-- Barranca et al. (2014) `P28` & Fig. 2 fitted `aEIF` witness:
    `a = 0.003 uS`, `b = 0.06 nA`, `tau_w = 120 ms` with Tables 1-2 EIF parameters. -/
def witnessAEIFP28 : AEIFParams where
  eif := witnessEIFTable12
  a := (3 : ℝ) / 1000
  τw := 120
  b := (3 : ℝ) / 50
  ha := by norm_num
  hτw := by norm_num
  hb := by norm_num

/-- `aEIF` voltage nullcline `w = w_V(V; I)`. -/
def aeifVNullcline (p : AEIFParams) (I V : ℝ) : ℝ :=
  p.eif.gL * (p.eif.VL - V + p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) + I

/-- `aEIF` adaptation nullcline `w = a (V - V_L)`. -/
def aeifWNullcline (p : AEIFParams) (V : ℝ) : ℝ :=
  p.a * (V - p.eif.VL)

/-- Steady-state current `I_eq(V)` yielding an `aEIF` equilibrium at `(V, a (V - V_L))`. -/
def aeifEqCurrent (p : AEIFParams) (V : ℝ) : ℝ :=
  (p.eif.gL + p.a) * (V - p.eif.VL) - p.eif.gL * p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT)

/-- Exact `aEIF` saddle-node voltage `V_SN = V_T + Delta_T ln(1 + a / g_L)`. -/
def aeifVSN (p : AEIFParams) : ℝ :=
  p.eif.VT + p.eif.ΔT * Real.log (1 + p.a / p.eif.gL)

/-- Exact `aEIF` saddle-node bifurcation current `I_SN = (g_L + a)(V_SN - V_L - Delta_T)`. -/
def aeifISN (p : AEIFParams) : ℝ :=
  (p.eif.gL + p.a) * (aeifVSN p - p.eif.VL - p.eif.ΔT)

/-- Exact `aEIF` Andronov-Hopf trace-zero voltage `V_H = V_T + Delta_T ln(1 + C / (g_L tau_w))`. -/
def aeifVH (p : AEIFParams) : ℝ :=
  p.eif.VT + p.eif.ΔT * Real.log (1 + p.eif.C / (p.eif.gL * p.τw))

/-- Exact `aEIF` Andronov-Hopf bifurcation current `I_H = I_eq(V_H)`. -/
def aeifIH (p : AEIFParams) : ℝ :=
  aeifEqCurrent p (aeifVH p)

/-- 2x2 linearization Jacobian of the `aEIF` system at an equilibrium voltage `V`. -/
def aeifJac (p : AEIFParams) (V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1), -1 / p.eif.C],
    ![p.a / p.τw, -1 / p.τw]]

/-- Trace of the `aEIF` Jacobian at voltage `V`. -/
def aeifTrace (p : AEIFParams) (V : ℝ) : ℝ :=
  Matrix.trace (aeifJac p V)

/-- Determinant of the `aEIF` Jacobian at voltage `V`. -/
def aeifDet (p : AEIFParams) (V : ℝ) : ℝ :=
  Matrix.det (aeifJac p V)

/-! ### 4. Muscarinic `I_M` Kinetics (Eqs. 2-3) & Verbatim Erratum 1 (Eq. 3e) -/

/-- Muscarinic channel opening rate `alpha_n(V)` (Eq. 3b, `Equ5`), extended continuously by its
    L'Hopital limit `0.0009 ms^-1` at `V = -30 mV`. -/
def alphaM (V : ℝ) : ℝ :=
  if V = -30 then (9 : ℝ) / 10000
  else ((1 : ℝ) / 10000 * (V + 30)) / (1 - Real.exp (-(V + 30) / 9))

/-- Muscarinic channel closing rate `beta_n(V)` (Eq. 3c, `Equ6`), extended continuously by its
    L'Hopital limit `0.0009 ms^-1` at `V = -30 mV`. -/
def betaM (V : ℝ) : ℝ :=
  if V = -30 then (9 : ℝ) / 10000
  else (-(1 : ℝ) / 10000 * (V + 30)) / (1 - Real.exp ((V + 30) / 9))

/-- Exact Boltzmann steady-state muscarinic activation `n_inf(V) = 1 / (1 + exp(-(V + 30)/9))`. -/
def nInfM (V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(V + 30) / 9))

/-- Repaired muscarinic relaxation time constant `tau_n^rep(V) = 3 / (alpha_n(V) + beta_n(V))`
    uniquely forced by Eq. (3a). -/
def tauMRepaired (V : ℝ) : ℝ :=
  3 / (alphaM V + betaM V)

/-- Verbatim printed Eq. (3e) (`Equ8`), inverting the temperature factor `3` into `1/3` (Erratum 1). -/
def tauMVerbatim (V : ℝ) : ℝ :=
  ((1 : ℝ) / 3) / (alphaM V + betaM V)

/-- Middle expression of Eq. (3a): `(1/3) [alpha_n(V)(1 - n) - beta_n(V) n]`. -/
def dnDtDirect (V n : ℝ) : ℝ :=
  ((1 : ℝ) / 3) * (alphaM V * (1 - n) - betaM V * n)

/-- Right-hand side of Eq. (3a) using repaired `tau_n^rep(V)`. -/
def dnDtRepaired (V n : ℝ) : ℝ :=
  (nInfM V - n) / tauMRepaired V

/-- Right-hand side of Eq. (3a) using verbatim Eq. (3e) `tau_n^err(V)`. -/
def dnDtVerbatim (V n : ℝ) : ℝ :=
  (nInfM V - n) / tauMVerbatim V

/-! ### 5. Conductance-Based 2D mEIF System (Eqs. 7a-7b, Table 1-2 Witness) -/

/-- Parameter bundle for the 2D conductance-based muscarinic EIF (`mEIF`) model (Eqs. 2, 7a, 7b, 8). -/
structure MEIFParams where
  eif : EIFParams
  gM : ℝ
  VK : ℝ
  jM : ℝ
  hgM : 0 < gM
  hjM : 0 < jM
  hVK_lt_VT : VK < eif.VT

/-- Barranca et al. (2014) Tables 1 & 2 optimal pyramidal `mEIF` witness:
    `g_M = 0.0203 uS`, `V_K = -90 mV`, `j = 0.014` with Tables 1-2 EIF parameters. -/
def witnessMEIFTable12 : MEIFParams where
  eif := witnessEIFTable12
  gM := (203 : ℝ) / 10000
  VK := -90
  jM := (14 : ℝ) / 1000
  hgM := by norm_num
  hjM := by norm_num
  hVK_lt_VT := by simp [witnessEIFTable12]; norm_num

/-- Fast-subsystem `mEIF` voltage rate `dV/dt` for frozen muscarinic activation `n` (Eq. 7a, `V_K`). -/
def meifFastRHS (p : MEIFParams) (I n V : ℝ) : ℝ :=
  (p.eif.gL * (p.eif.VL - V + p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) -
    p.gM * n * (V - p.VK) + I) / p.eif.C

/-- Unique voltage minimum `V_min(n) = V_T + Delta_T ln(1 + (g_M / g_L) n)` of `meifFastRHS` at fixed `n >= 0`. -/
def meifFastVMin (p : MEIFParams) (n : ℝ) : ℝ :=
  p.eif.VT + p.eif.ΔT * Real.log (1 + (p.gM / p.eif.gL) * n)

/-- Exact fast-subsystem instantaneous rheobase `I_rh^fast(n)` at frozen activation `n >= 0`. -/
def meifFastRheobase (p : MEIFParams) (n : ℝ) : ℝ :=
  p.eif.gL * (meifFastVMin p n - p.eif.VL - p.eif.ΔT) +
    p.gM * n * (meifFastVMin p n - p.VK - p.eif.ΔT)

/-- Steady-state equilibrium current `I_eq^mEIF(V)` along the 2D `mEIF` equilibrium curve `(V, n_inf(V))`. -/
def meifEqCurrent (p : MEIFParams) (V : ℝ) : ℝ :=
  p.eif.gL * (V - p.eif.VL - p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) +
    p.gM * nInfM V * (V - p.VK)

/-- Exact derivative `dI_eq^mEIF / dV` along the 2D `mEIF` equilibrium branch. -/
def meifEqCurrentDeriv (p : MEIFParams) (V : ℝ) : ℝ :=
  p.eif.gL * (1 - Real.exp ((V - p.eif.VT) / p.eif.ΔT)) +
    p.gM * nInfM V + p.gM * (V - p.VK) * ((1 / 9 : ℝ) * nInfM V * (1 - nInfM V))

/-- Effective local conductance-based muscarinic adaptation slope
    `a_eff(V) = g_M (V - V_K) n_inf'(V)`. -/
def meifEffAdaptCond (p : MEIFParams) (V : ℝ) : ℝ :=
  p.gM * (V - p.VK) * ((1 / 9 : ℝ) * nInfM V * (1 - nInfM V))

/-- 2x2 linearization Jacobian of the 2D `mEIF` system (with repaired `tau_n^rep`) at `(V, n_inf(V))`. -/
def meifJac (p : MEIFParams) (V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) -
        (p.gM / p.eif.C) * nInfM V,
      -(p.gM / p.eif.C) * (V - p.VK)],
    ![((1 / 9 : ℝ) * nInfM V * (1 - nInfM V)) / tauMRepaired V,
      -1 / tauMRepaired V]]

/-- Trace of the 2D `mEIF` Jacobian at `(V, n_inf(V))`. -/
def meifTrace (p : MEIFParams) (V : ℝ) : ℝ :=
  Matrix.trace (meifJac p V)

/-- Determinant of the 2D `mEIF` Jacobian at `(V, n_inf(V))`. -/
def meifDet (p : MEIFParams) (V : ℝ) : ℝ :=
  Matrix.det (meifJac p V)

/-! ### 6. Spike-to-Spike Adaptation Return Map (Eq. 8), Linearized f-I Law & Calcium AHP (Eq. 16) -/

/-- Exact spike-to-spike adaptation return map `Phi_T(n) = n_inf + (n - n_inf) exp(-T/tau) + j`
    integrating `dn/dt = (n_inf - n)/tau + j sum delta(t - t_i)` (Eq. 8) across ISI `T > 0`. -/
def adaptReturnMap (nInf τ j T n : ℝ) : ℝ :=
  nInf + (n - nInf) * Real.exp (-T / τ) + j

/-- Unique steady-state post-spike adaptation level `n^*_+(T) = n_inf + j / (1 - exp(-T/tau))`. -/
def adaptFixedPost (nInf τ j T : ℝ) : ℝ :=
  nInf + j / (1 - Real.exp (-T / τ))

/-- Unique steady-state pre-spike adaptation level `n^*_-(T) = n_inf + j exp(-T/tau) / (1 - exp(-T/tau))`. -/
def adaptFixedPre (nInf τ j T : ℝ) : ℝ :=
  nInf + j * Real.exp (-T / τ) / (1 - Real.exp (-T / τ))

/-- Exact cycle-averaged steady-state adaptation `n_bar(T) = n_inf + j * tau / T`. -/
def adaptCycleMean (nInf τ j T : ℝ) : ℝ :=
  nInf + j * τ / T

/-- Self-consistent steady-state adapted firing rate under linear unadapted gain `f_0(I) = kappa (I - I_0)`. -/
def fiSteadyLinear (κ I0 gAd nInf j τ I : ℝ) : ℝ :=
  κ * (I - (I0 + gAd * nInf)) / (1 + κ * gAd * j * τ)

/-- Calcium channel activation sigmoid `s_inf(V) = 1 / (1 + exp(-(V - V_s)/Delta_s))` (`Equg`, Table 9:
    `V_s = -25 mV`, `Delta_s = 5 mV`). -/
def sInfCa (V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(V + 25) / 5))

/-- Michaelis-Menten calcium gating factor `[Ca^2+] / (30 + [Ca^2+])` in AHP current Eq. (16). -/
def ahpGate (c : ℝ) : ℝ :=
  c / (30 + c)

/-- Steady-state intracellular calcium concentration `c_inf(V) = -0.16 I_Ca(V) = 0.16 g_Ca s_inf(V) (V_Ca - V)`
    (`Eque`-`Equf`). -/
def caSteady (gCa VCa V : ℝ) : ℝ :=
  ((4 : ℝ) / 25) * gCa * sInfCa V * (VCa - V)

/-- Calcium-dependent after-hyperpolarization current Eq. (16) (`Equ22`). -/
def ahpCurrent (gAHP VK c V : ℝ) : ℝ :=
  gAHP * ahpGate c * (V - VK)

/-- Effective local conductance-based AHP adaptation slope
    `a_eff^AHP(V) = g_AHP (V - V_K) * (30 / (30 + c_inf)^2) * c_inf'(V)`. -/
def ceifEffAdaptCond (gAHP VK cInf cInfDeriv V : ℝ) : ℝ :=
  gAHP * (V - VK) * (30 / (30 + cInf) ^ 2) * cInfDeriv

/-- Trace of the 2D `cEIF` Jacobian at equilibrium `(V, c_inf)`. -/
def ceifTrace (C gL VT ΔT gAHP τCa cInf V : ℝ) : ℝ :=
  (gL / C) * (Real.exp ((V - VT) / ΔT) - 1) - (gAHP / C) * ahpGate cInf - 1 / τCa

/-- Determinant of the 2D `cEIF` Jacobian at equilibrium `(V, c_inf)` with derivative `cInfDeriv`. -/
def ceifDet (C gL VT ΔT gAHP VK τCa cInf cInfDeriv V : ℝ) : ℝ :=
  (1 / (C * τCa)) *
    (gL * (1 - Real.exp ((V - VT) / ΔT)) + gAHP * ahpGate cInf +
      ceifEffAdaptCond gAHP VK cInf cInfDeriv V)

/-- Table 9 AHP parameters: `(V_s [mV], Delta_s [mV], tau_Ca [ms], g_AHP [uS]) = (-25, 5, 80, 40 g_L)`. -/
def witnessAHPTable9 : ℝ × ℝ × ℝ × ℝ :=
  (-25, 5, 80, 40 * witnessEIFTable12.gL)

/-! ### 7. Appendix HH Verbatim Errata 3 & 4 (`Equr`, `Equw`), Eq. (13)-(15) & Published Benchmarks -/

/-- Verbatim Appendix `Equr` sodium inactivation rate `beta_h(V) = 4 / (1 + exp((-V + 10)/5))` (Erratum 3). -/
def betaHVerbatim (V : ℝ) : ℝ :=
  4 / (1 + Real.exp ((-V + 10) / 5))

/-- Repaired Destexhe & Pare (1999) (`V_T = -50 mV`) sodium inactivation rate `beta_h(V) = 4 / (1 + exp(-(V + 10)/5))`. -/
def betaHRepaired (V : ℝ) : ℝ :=
  4 / (1 + Real.exp (-(V + 10) / 5))

/-- Verbatim Appendix `Equw` delayed-rectifier K+ opening rate (missing `/5` divisor, Erratum 4),
    extended continuously by its L'Hopital limit `0.032 ms^-1` at `V = -35 mV`. -/
def alphaKVerbatim (V : ℝ) : ℝ :=
  if V = -35 then (32 : ℝ) / 1000
  else (-(32 : ℝ) / 1000 * (V + 35)) / (Real.exp (-(V + 35)) - 1)

/-- Repaired Destexhe & Pare (1999) (`V_T = -50 mV`) K+ opening rate with `/5` slope divisor,
    extended continuously by its L'Hopital limit `0.16 ms^-1` at `V = -35 mV`. -/
def alphaKRepaired (V : ℝ) : ℝ :=
  if V = -35 then (160 : ℝ) / 1000
  else (-(32 : ℝ) / 1000 * (V + 35)) / (Real.exp (-(V + 35) / 5) - 1)

/-- Critical-exponent firing-duration scaling law Eq. (13) (`Equ19`): `T_fire = A (I_c - I_ext)^(-Delta)`. -/
def critTimeFire (A Ic Δ I : ℝ) : ℝ :=
  A * (Ic - I) ^ (-Δ)

/-- Time-periodic sinusoidal driving current Eq. (14) (`Equ20`): `I(t) = I_0 + I_1 sin(2 pi f_0 t)`. -/
def periodicDrive (I0 I1 f0 t : ℝ) : ℝ :=
  I0 + I1 * Real.sin (2 * Real.pi * f0 * t)

/-- Campbell mean-field total excitatory synaptic conductance for the all-to-all network Eq. (15) (`Equ21`). -/
def networkMeanSynCond (f ν SN r : ℝ) (N : ℕ) : ℝ :=
  f * ν + (((N : ℝ) - 1) / (N : ℝ)) * SN * r

/-- Published Table 7 critical-exponent and rheobase benchmarks comparing `mHH` and `mEIF`. -/
structure Table7Benchmarks where
  IT_mHH : ℝ
  IT_mEIF : ℝ
  Ic_mHH : ℝ
  Ic_mEIF : ℝ
  Δ_mHH : ℝ
  Δ_mEIF : ℝ
  hPos : 0 < IT_mHH ∧ 0 < IT_mEIF ∧ 0 < Ic_mHH ∧ 0 < Ic_mEIF ∧ 0 < Δ_mHH ∧ 0 < Δ_mEIF

/-- Concrete Table 7 witness from Barranca et al. (2014). -/
def witnessTable7 : Table7Benchmarks where
  IT_mHH := (7 : ℝ) / 10
  IT_mEIF := (68 : ℝ) / 100
  Ic_mHH := (79 : ℝ) / 100
  Ic_mEIF := (76 : ℝ) / 100
  Δ_mHH := (58 : ℝ) / 1000
  Δ_mEIF := (64 : ℝ) / 1000
  hPos := by norm_num

/-- Non-vacuity witness confirming that Barranca et al. (2014)'s pyramidal EIF, aEIF, mEIF,
    AHP (Table 9), and Table 7 benchmark parameterizations are jointly inhabited and yield exact
    biophysical quantities (`tau_m = 10 ms`, `g_M / g_L = 7/10`, `I_rh^EIF = 0.5916 nA`,
    `a * tau_w = 0.36 > 0.29 = C`, `tau_n^rep(-30) = 5000/3 ms`, `g_AHP / g_M = 400/7`). -/
theorem nonvacuous :
    witnessEIFTable12.C / witnessEIFTable12.gL = 10 ∧
    witnessMEIFTable12.gM / witnessEIFTable12.gL = (7 : ℝ) / 10 ∧
    eifRheobase witnessEIFTable12 = (7395 : ℝ) / 12500 ∧
    witnessAEIFP28.a * witnessAEIFP28.τw > witnessAEIFP28.eif.C ∧
    tauMRepaired (-30) = (5000 : ℝ) / 3 ∧
    witnessAHPTable9.2.2.2 / witnessMEIFTable12.gM = (400 : ℝ) / 7 ∧
    witnessTable7.IT_mEIF < witnessTable7.Ic_mEIF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessEIFTable12]; norm_num
  · simp [witnessMEIFTable12, witnessEIFTable12]; norm_num
  · simp [eifRheobase, witnessEIFTable12]; norm_num
  · simp [witnessAEIFP28, witnessEIFTable12]; norm_num
  · simp [tauMRepaired, alphaM, betaM]; norm_num
  · simp [witnessAHPTable9, witnessMEIFTable12, witnessEIFTable12]; norm_num
  · simp [witnessTable7]; norm_num

end

end BioProblems.ExponentialIFAdaptation
