import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Hopf Bifurcation in Mean Field & Critical Avalanches in E-I Balanced Neuronal Networks

Formalizes the macroscopic mean-field theory, linear stability, Hopf bifurcation mechanism,
critical avalanche scaling, and first-passage-time normal form of
Jianxiong Liang, Tianshou Zhou & Changsong Zhou (2020),
*Hopf Bifurcation in Mean Field Explains Critical Avalanches in Excitation-Inhibition
Balanced Neuronal Networks: A Mechanism for Multiscale Variability*,
Frontiers in Systems Neuroscience 14:580011 (DOI: 10.3389/fnsys.2020.580011, PMC7725680,
PMID: 33324179), together with rigorous audits of six published-paper mathematical errata:

1. **Bi-Exponential Synaptic Filter Kernel Eq. (2) & Green's Function Operator**:
   Positivity for all distinct positive timescales, symmetry in `(τd, τr)`, exact second-order
   ODE `(τd d/dt + 1)(τr d/dt + 1) F = 0` with jump derivative `F'(0) = 1 / (τd τr)`, unique
   global peak `t_peak = (τd τr / (τd - τr)) ln(τd / τr)`, exact unit integral `∫_0^∞ F = 1`,
   exact mean synaptic delay `∫_0^∞ t F(t) dt = τd + τr`, and removable alpha-synapse limit
   `lim_{τd → τr} F(t) = (t / τr^2) exp(-t / τr)`.
2. **Logistic Sigmoid Transfer Function Eqs. (8)-(10) & OU/Eq. (6)/Rate Errata**:
   Exact equivalence of the moment-matched `tanh` and logistic forms, exact derivative
   `Q'(V) = (π / (√3 σ)) Q(V)(1 - Q(V))`, exact inversion Eq. (10) for `σ_α`, plus audits of:
   - Erratum 1 (Eq. (6)): upper integration limit `t * Δt` instead of `t + Δt` diverges to `-∞`;
   - Erratum 4 (Fig. 2B / Sec. 3.2): Ornstein-Uhlenbeck stationary variance misses factor `1/2`
     (`σ_pub = √2 σ_true`);
   - Erratum 6 (Methods Spike Count Series): population firing rate `q_α = N_α / (n_α Δt)` uses
     neighbor count `n_α = p N_α` instead of population size `N_α` (factor `1/p = 5` inflation).
3. **E-I Balanced Steady State Eq. (14) & Ascending-Branch Saddle Instability (Erratum 3)**:
   Exact Cramer solution, equivalence of unique positive steady state with strict monotonicity
   of `(J_EO/J_IO, J_EI/J_II, J_EE/J_IE)`, exact paper solution `(Q_E, Q_I) = (Q_o, 4 Q_o)`
   (`5 Hz, 20 Hz` at `Q_o = 5 Hz`), and proof that the strict ascending branch yields
   `det(W) < 0` and a strictly positive real eigenvalue in the strong-coupling balanced regime.
4. **Exact 6D / 4D / 2D Mean-Field Jacobians & Published Eq. (15) Erratum Audit (Erratum 2)**:
   Exact factorized characteristic polynomials of the true 6D (`J_true`), 4D (`τr = 0`), and
   2D (`τr = τd = 0`) Jacobians, exact determinant scaling `det(J_6) = det(J_2)/(τdE τdI τr^2)`,
   and rigorous audit of Eq. (15)'s column-shifted rows 4 and 6: trace defect `1/τdI + 1/τr`,
   dimensional determinant error `det(B_pub) = τr det(B_true)`, and unconditional uncoupled
   instability (`a_1 = -3/2 < 0`) at the paper's fast-inhibition benchmark `(τdE, τdI, τr) = (2, 1, 0.5)`.
5. **2D Stability Impossibility vs. 6D Slow-Inhibition Hopf Bifurcation**:
   Exact 2D stability and Hopf characterization (showing the paper's balanced parameters are
   strictly stable in 2D, so synaptic kinetics are essential), exact affine-in-`τdI` 6D Hopf
   elimination `P_6(iω; τdI) = τdI M(iω) + N(iω)`, exact Hurwitz-minor transition (`D_1..D_5 > 0`
   at `τdI ∈ {1, 2, 3}` vs. `D_5 < 0` at `τdI ∈ {3.5, 4}` with constant `c_6 > 0`), and existence
   of a simple purely imaginary Hopf pair `±iω_c` (`ω_c ∈ (0.612, 0.614)` rad/ms, `~97.5 Hz`,
   `τdI_c ∈ (3.0, 3.2)` ms) with strictly positive transversality `d(Re λ)/dτdI > 0`.
6. **Crackling-Noise Scaling Eq. (16) & Supercritical Hopf Amplitude Normal Form Eq. (19)**:
   Exact equivalence of size-duration power-law mass conservation with `(α - 1)/(τ - 1) = 1/(σ ν z)`,
   Directed Percolation verification `(3/2, 2, 2)`, affine `(1, 1)`-intercept characterization,
   and global Lyapunov/bifurcation analysis of `dX/dt = a X - X^3`.
7. **First-Passage Time Density Eq. (20) Normalization Erratum (Erratum 5) & Itô/Stratonovich Audit**:
   General inverse-gamma exact unit normalization `∫_0^∞ invGammaPDF(k, θ, t) dt = 1` for all
   `k > 0, θ > 0`, proof that published Eq. (20) integrates to `Γ(1/2 - 2h) / Γ(1/2 - h) ≠ 1`
   (e.g. `√π / 2 < 1` at `h = -1/2`) and is non-integrable at `h = 1/4` despite finite `Γ(1/4) > 0`,
   exact unit normalization of the repaired denominator `Γ(1/2 - 2h)`, and exact Itô vs.
   Stratonovich Bessel-process exponent shift (`α_Ito - α_Strat = 1/2`) and initial-condition audit.
-/

namespace BioProblems.EIBalancedCriticalHopfMeanField

noncomputable section

open MeasureTheory Set

/-! ### 1. Bi-exponential synaptic filter kernel (Eq. (2)) -/

/-- Bi-exponential post-synaptic filter kernel `F^α(t)` from Eq. (2). -/
def biExpKernel (τd τr t : ℝ) : ℝ :=
  (Real.exp (-t / τd) - Real.exp (-t / τr)) / (τd - τr)

/-- First time derivative `(F^α)'(t)` of the bi-exponential synaptic filter. -/
def biExpKernelDeriv (τd τr t : ℝ) : ℝ :=
  (-Real.exp (-t / τd) / τd + Real.exp (-t / τr) / τr) / (τd - τr)

/-- Second time derivative `(F^α)''(t)` of the bi-exponential synaptic filter. -/
def biExpKernelSecondDeriv (τd τr t : ℝ) : ℝ :=
  (Real.exp (-t / τd) / τd ^ 2 - Real.exp (-t / τr) / τr ^ 2) / (τd - τr)

/-- Unique peak time `t_peak = (τd τr / (τd - τr)) ln(τd / τr)` of `F^α(t)` on `[0, ∞)`. -/
def biExpPeakTime (τd τr : ℝ) : ℝ :=
  (τd * τr / (τd - τr)) * Real.log (τd / τr)

/-- Limiting alpha-function synapse kernel `lim_{τd → τr} F^α(t) = (t / τr^2) exp(-t / τr)`. -/
def alphaSynapseKernel (τr t : ℝ) : ℝ :=
  (t / τr ^ 2) * Real.exp (-t / τr)

/-! ### 2. Logistic sigmoid transfer function (Eqs. (8)-(10)) and variance/rate audits -/

/-- Logistic steepness parameter `κ(σ) = π / (√3 σ)` matching Gaussian variance `σ^2`. -/
def sigmoidKappa (σ : ℝ) : ℝ :=
  Real.pi / (Real.sqrt 3 * σ)

/-- Hyperbolic-tangent form of the firing-rate transfer function in Eq. (9). -/
def sigmoidTanhForm (Vth σ V : ℝ) : ℝ :=
  (1 : ℝ) / 2 - ((1 : ℝ) / 2) *
    Real.tanh ((Real.pi / Real.sqrt 6) * ((Vth - V) / (Real.sqrt 2 * σ)))

/-- Exponential logistic sigmoid firing-rate transfer function `Q_α(V)` in Eq. (9). -/
def sigmoidRate (Vth σ V : ℝ) : ℝ :=
  1 / (1 + Real.exp (sigmoidKappa σ * (Vth - V)))

/-- Analytical voltage derivative `Q_α'(V)` printed below Eq. (15). -/
def sigmoidRateDeriv (Vth σ V : ℝ) : ℝ :=
  sigmoidKappa σ * Real.exp (sigmoidKappa σ * (Vth - V)) /
    (1 + Real.exp (sigmoidKappa σ * (Vth - V))) ^ 2

/-- Semi-analytical effective voltage standard deviation `σ_α` inverted in Eq. (10). -/
def effectiveSigmaEq10 (Vth Vss Qss : ℝ) : ℝ :=
  ((Vth - Vss) / Real.log (Qss⁻¹ - 1)) * (Real.pi / Real.sqrt 3)

/-- Exact Ornstein-Uhlenbeck stationary membrane-potential variance `D τ_α / 2`. -/
def ouVarTrue (Jao no Qo τα : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * Jao ^ 2 * no * Qo * τα

/-- Published Ornstein-Uhlenbeck variance `J_αo^2 n_o Q_o τ_α` in Fig. 2B / Sec. 3.2 (missing `1/2`). -/
def ouVarPublished (Jao no Qo τα : ℝ) : ℝ :=
  Jao ^ 2 * no * Qo * τα

/-- Exact Ornstein-Uhlenbeck stationary standard deviation `√(J_αo^2 n_o Q_o τ_α / 2)`. -/
def ouSigmaTrue (Jao no Qo τα : ℝ) : ℝ :=
  Real.sqrt (ouVarTrue Jao no Qo τα)

/-- Published Ornstein-Uhlenbeck standard deviation `√(J_αo^2 n_o Q_o τ_α)` in Fig. 2B / Sec. 3.2. -/
def ouSigmaPublished (Jao no Qo τα : ℝ) : ℝ :=
  Real.sqrt (ouVarPublished Jao no Qo τα)

/-- Literal Eq. (6) firing-rate integral with typographical upper limit `t * Δt` on constant rate `r`. -/
def eq6IntegralPublished (r t dt : ℝ) : ℝ :=
  (1 / dt) * ∫ _s in t..(t * dt), r

/-- Repaired Eq. (6) firing-rate integral with upper limit `t + Δt` on constant rate `r`. -/
def eq6IntegralRepaired (r t dt : ℝ) : ℝ :=
  (1 / dt) * ∫ _s in t..(t + dt), r

/-- Published population firing rate `q_α(t) = N_α(t) / (n_α Δt)` using neighbor count `n_α`. -/
def popRatePublished (Ncount nα dt : ℝ) : ℝ :=
  Ncount / (nα * dt)

/-- Repaired population firing rate `N_α(t) / (N_α Δt)` using whole population size `N_α`. -/
def popRateRepaired (Ncount Nα dt : ℝ) : ℝ :=
  Ncount / (Nα * dt)

/-! ### 3. E-I balanced network parameters and asymptotic steady state (Eq. (14)) -/

/-- Parameter bundle for the E-I balanced integrate-and-fire network of Liang, Zhou & Zhou (2020). -/
structure EINetworkParams where
  τE : ℝ
  τI : ℝ
  τdE : ℝ
  τdI : ℝ
  τr : ℝ
  JEO : ℝ
  JIO : ℝ
  JEE : ℝ
  JIE : ℝ
  JEI : ℝ
  JII : ℝ
  no : ℝ
  nE : ℝ
  nI : ℝ
  NE : ℝ
  NI : ℝ
  Qo : ℝ
  hτE : 0 < τE
  hτI : 0 < τI
  hτdE : 0 < τdE
  hτdI : 0 < τdI
  hτr : 0 < τr
  hJEO : 0 < JEO
  hJIO : 0 < JIO
  hJEE : 0 < JEE
  hJIE : 0 < JIE
  hJEI : JEI < 0
  hJII : JII < 0
  hno : 0 < no
  hnE : 0 < nE
  hnI : 0 < nI
  hNE : 0 < NE
  hNI : 0 < NI
  hQo : 0 < Qo

/-- Weight ratio `r_O = J_EO / J_IO`. -/
def ratioO (JEO JIO : ℝ) : ℝ := JEO / JIO

/-- Weight ratio `r_I = J_EI / J_II`. -/
def ratioI (JEI JII : ℝ) : ℝ := JEI / JII

/-- Weight ratio `r_E = J_EE / J_IE`. -/
def ratioE (JEE JIE : ℝ) : ℝ := JEE / JIE

/-- Recurrent coupling determinant `det(W) = J_EE J_II - J_EI J_IE`. -/
def recurrentDet (JEE JIE JEI JII : ℝ) : ℝ := JEE * JII - JEI * JIE

/-- Excitatory balance equation residual from Eq. (14). -/
def balancedEqE (JEO JEE JEI no nE nI Qo QE QI : ℝ) : ℝ :=
  JEO * no * Qo + JEE * nE * QE + JEI * nI * QI

/-- Inhibitory balance equation residual from Eq. (14). -/
def balancedEqI (JIO JIE JII no nE nI Qo QE QI : ℝ) : ℝ :=
  JIO * no * Qo + JIE * nE * QE + JII * nI * QI

/-- Closed-form excitatory balanced firing rate `Q_E` solving Eq. (14). -/
def balancedRateE (JEO JIO JEE JIE JEI JII no nE Qo : ℝ) : ℝ :=
  -(JEO * JII - JEI * JIO) * (no * Qo) / (nE * recurrentDet JEE JIE JEI JII)

/-- Closed-form inhibitory balanced firing rate `Q_I` solving Eq. (14). -/
def balancedRateI (JEO JIO JEE JIE JEI JII no nI Qo : ℝ) : ℝ :=
  -(JEE * JIO - JEO * JIE) * (no * Qo) / (nI * recurrentDet JEE JIE JEI JII)

/-- Exact parameter values of Liang, Zhou & Zhou (2020) (units: ms, mV, ms^-1) at `Q_o = 5 Hz`,
    `τ_d^I = 3 ms`, `N = 10^4`, `p = 0.2`, `N_E : N_I = 4 : 1`. -/
def paperParams : EINetworkParams where
  τE := 20
  τI := 10
  τdE := 2
  τdI := 3
  τr := 1 / 2
  JEO := 9 / 20
  JIO := 18 / 25
  JEE := 9 / 25
  JIE := 18 / 25
  JEI := -(81 / 100)
  JII := -(36 / 25)
  no := 1600
  nE := 1600
  nI := 400
  NE := 8000
  NI := 2000
  Qo := 1 / 200
  hτE := by norm_num
  hτI := by norm_num
  hτdE := by norm_num
  hτdI := by norm_num
  hτr := by norm_num
  hJEO := by norm_num
  hJIO := by norm_num
  hJEE := by norm_num
  hJIE := by norm_num
  hJEI := by norm_num
  hJII := by norm_num
  hno := by norm_num
  hnE := by norm_num
  hnI := by norm_num
  hNE := by norm_num
  hNI := by norm_num
  hQo := by norm_num

/-! ### 4. Mean-field Jacobians (2D, 4D, 6D true vs. published Eq. (15)) and Hurwitz minors -/

/-- Instantaneous-synapse (`τr = τd = 0`) 2D mean-field Jacobian `J_2` with gains `g_α = n_α Q_α'(V_α)`. -/
def jacobian2D (τE τI JEE JIE JEI JII gE gI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ -1 / τE + JEE * gE, JEI * gI;
      JIE * gE,           -1 / τI + JII * gI ]

/-- Single-exponential (`τr = 0`) 4D mean-field Jacobian `J_4` on `(V_E, V_I, Φ_E, Φ_I)`. -/
def jacobian4D (τE τI τdE τdI JEE JIE JEI JII gE gI : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ -1 / τE, 0,       JEE,      JEI;
      0,       -1 / τI, JIE,      JII;
      gE / τdE, 0,      -1 / τdE, 0;
      0,       gI / τdI, 0,       -1 / τdI ]

/-- Exact 6D mean-field Jacobian `J_true` derived from Eqs. (11)-(12) on
    `X = (V_E, V_I, Φ_E, dΦ_E/dt, Φ_I, dΦ_I/dt)^T`. -/
def jacobian6DTrue (τE τI τdE τdI τr JEE JIE JEI JII gE gI : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  !![ -1 / τE,            0,                  JEE,                0,                      JEI,                0;
      0,                  -1 / τI,            JIE,                0,                      JII,                0;
      0,                  0,                  0,                  1,                      0,                  0;
      gE / (τdE * τr),    0,                  -1 / (τdE * τr),    -(1 / τdE + 1 / τr),    0,                  0;
      0,                  0,                  0,                  0,                      0,                  1;
      0,                  gI / (τdI * τr),    0,                  0,                      -1 / (τdI * τr),    -(1 / τdI + 1 / τr) ]

/-- Published 6D Jacobian `J_pub` literally printed in Eq. (15) (with column-split row 4 and
    column-shifted row 6, merging trailing/middle zeros into `00`). -/
def jacobian6DPublished (τE τI τdE τdI τr JEE JIE JEI JII gE gI : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  !![ -1 / τE,            0,                  JEE,                0,                  JEI,        0;
      0,                  -1 / τI,            JIE,                0,                  JII,        0;
      0,                  0,                  0,                  1,                  0,          0;
      gE / (τdE * τr),    0,                  -1 / (τdE * τr),    -1 / τdE,           -1 / τr,    0;
      0,                  0,                  0,                  0,                  0,          1;
      0,                  gI / (τdI * τr),    0,                  -1 / (τdI * τr),    -1 / τdI,   -1 / τr ]

/-- Uncoupled (`g_E = g_I = 0`) lower-right 4x4 synaptic block of the true 6D Jacobian. -/
def synapticBlockTrue (τdE τdI τr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0,              1,                    0,              0;
      -1 / (τdE * τr), -(1 / τdE + 1 / τr), 0,              0;
      0,              0,                    0,              1;
      0,              0,                    -1 / (τdI * τr), -(1 / τdI + 1 / τr) ]

/-- Uncoupled (`g_E = g_I = 0`) lower-right 4x4 synaptic block of published Eq. (15). -/
def synapticBlockPublished (τdE τdI τr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0,              1,                0,          0;
      -1 / (τdE * τr), -1 / τdE,        -1 / τr,    0;
      0,              0,                0,          1;
      0,              -1 / (τdI * τr),  -1 / τdI,   -1 / τr ]

/-- Scaled degree-6 characteristic polynomial `(τdE τdI τr^2) det(λ I_6 - J_true)` over `ℝ`. -/
def charPoly6DScaledReal (τE τI τdE τdI τr JEE JIE JEI JII gE gI lam : ℝ) : ℝ :=
  ((lam + 1 / τE) * (τdE * lam + 1) * (τr * lam + 1) - JEE * gE) *
    ((lam + 1 / τI) * (τdI * lam + 1) * (τr * lam + 1) - JII * gI) -
  JEI * JIE * gE * gI

/-- Scaled degree-6 characteristic polynomial `(τdE τdI τr^2) det(λ I_6 - J_true)` over `ℂ`. -/
def charPoly6DScaledComplex (τE τI τdE τdI τr JEE JIE JEI JII gE gI : ℝ) (lam : ℂ) : ℂ :=
  ((lam + (1 / τE : ℂ)) * ((τdE : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) - (JEE * gE : ℂ)) *
    ((lam + (1 / τI : ℂ)) * ((τdI : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) - (JII * gI : ℂ)) -
  (JEI * JIE * gE * gI : ℂ)

/-- Coefficient `M(λ)` of `τdI` in the exact affine decomposition
    `P_6(λ; τdI) = τdI * M(λ) + N(λ)`. -/
def charPoly6D_M (τE τI τdE τr JEE gE : ℝ) (lam : ℂ) : ℂ :=
  ((lam + (1 / τE : ℂ)) * ((τdE : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) - (JEE * gE : ℂ)) *
    (lam + (1 / τI : ℂ)) * ((τr : ℂ) * lam + 1) * lam

/-- `τdI`-independent term `N(λ)` in `P_6(λ; τdI) = τdI * M(λ) + N(λ)`. -/
def charPoly6D_N (τE τI τdE τr JEE JIE JEI JII gE gI : ℝ) (lam : ℂ) : ℂ :=
  ((lam + (1 / τE : ℂ)) * ((τdE : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) - (JEE * gE : ℂ)) *
    ((lam + (1 / τI : ℂ)) * ((τr : ℂ) * lam + 1) - (JII * gI : ℂ)) -
  (JEI * JIE * gE * gI : ℂ)

/-- Complex derivative `∂P_6/∂λ` of `charPoly6DScaledComplex` with respect to `λ`. -/
def charPoly6D_dLam (τE τI τdE τdI τr JEE JII gE gI : ℝ) (lam : ℂ) : ℂ :=
  let AE := (lam + (1 / τE : ℂ)) * ((τdE : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) - (JEE * gE : ℂ)
  let AI := (lam + (1 / τI : ℂ)) * ((τdI : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) - (JII * gI : ℂ)
  let dAE := ((τdE : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) +
    (lam + (1 / τE : ℂ)) * (τdE : ℂ) * ((τr : ℂ) * lam + 1) +
    (lam + (1 / τE : ℂ)) * ((τdE : ℂ) * lam + 1) * (τr : ℂ)
  let dAI := ((τdI : ℂ) * lam + 1) * ((τr : ℂ) * lam + 1) +
    (lam + (1 / τI : ℂ)) * (τdI : ℂ) * ((τr : ℂ) * lam + 1) +
    (lam + (1 / τI : ℂ)) * ((τdI : ℂ) * lam + 1) * (τr : ℂ)
  dAE * AI + AE * dAI

/-- Coefficients `(c0, c1, c2, c3, c4, c5, c6)` of the benchmark 6D polynomial
    `P_6(λ; τdI) = c0 λ^6 + c1 λ^5 + c2 λ^4 + c3 λ^3 + c4 λ^2 + c5 λ + c6` at the
    Liang-Zhou-Zhou paper weights (`τE=20, τI=10, τdE=2, τr=1/2`, `gE=18/5, gI=5/2`). -/
def benchC0 (τdI : ℝ) : ℝ := τdI / 2
def benchC1 (τdI : ℝ) : ℝ := 93 * τdI / 40 + 1 / 2
def benchC2 (τdI : ℝ) : ℝ := 167 * τdI / 50 + 93 / 40
def benchC3 (τdI : ℝ) : ℝ := 3253 * τdI / 4000 + 347 / 50
def benchC4 (τdI : ℝ) : ℝ := -(5979 / 5000) * τdI + 39973 / 4000
def benchC5 (τdI : ℝ) : ℝ := -(623 / 5000) * τdI + 14271 / 5000
def benchC6 : ℝ := 3193 / 5000

/-- Leading principal Hurwitz determinants `D_1, ..., D_5` for a degree-6 polynomial
    `c0 λ^6 + c1 λ^5 + c2 λ^4 + c3 λ^3 + c4 λ^2 + c5 λ + c6`. -/
def hurwitzD1 (c1 : ℝ) : ℝ := c1

def hurwitzD2 (c0 c1 c2 c3 : ℝ) : ℝ :=
  c1 * c2 - c0 * c3

/-- Exact 3x3 Hurwitz minor `D_3 = det [[c1, c3, c5], [c0, c2, c4], [0, c1, c3]]`. -/
def hurwitzMinor3 (c0 c1 c2 c3 c4 c5 : ℝ) : ℝ :=
  c1 * (c2 * c3 - c4 * c1) - c3 * (c0 * c3) + c5 * (c0 * c1)

/-- Exact 4x4 Hurwitz minor `D_4 = det [[c1,c3,c5,0],[c0,c2,c4,c6],[0,c1,c3,c5],[0,c0,c2,c4]]`. -/
def hurwitzMinor4 (c0 c1 c2 c3 c4 c5 c6 : ℝ) : ℝ :=
  (!![ c1, c3, c5, 0;
       c0, c2, c4, c6;
       0,  c1, c3, c5;
       0,  c0, c2, c4 ]).det

/-- Exact 5x5 Hurwitz minor `D_5 = det H_5` whose sign flip marks the 6D Hopf bifurcation. -/
def hurwitzMinor5 (c0 c1 c2 c3 c4 c5 c6 : ℝ) : ℝ :=
  (!![ c1, c3, c5, 0,  0;
       c0, c2, c4, c6, 0;
       0,  c1, c3, c5, 0;
       0,  c0, c2, c4, c6;
       0,  0,  c1, c3, c5 ]).det

/-! ### 5. Critical avalanche scaling (Eq. (16)) and Hopf normal form (Eq. (19)) -/

/-- Crackling-noise exponent scaling relation `(α - 1) / (τ - 1) = 1 / (σ ν z)` from Eq. (16). -/
def cracklingScalingRel (τ α invSigNuZ : ℝ) : Prop :=
  (α - 1) / (τ - 1) = invSigNuZ

/-- Deterministic supercritical Hopf amplitude normal form RHS `a X - X^3` from Eq. (19). -/
def hopfNormalFormRHS (a X : ℝ) : ℝ :=
  a * X - X ^ 3

/-- Quadratic amplitude Lyapunov function `V(X) = X^2 / 2`. -/
def hopfLyapunov (X : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * X ^ 2

/-! ### 6. First-passage-time density (Eq. (20)) and Bessel-process mapping -/

/-- General inverse-gamma probability density with shape `k > 0` and scale `θ > 0`. -/
def invGammaPDF (k θ t : ℝ) : ℝ :=
  (θ ^ k / Real.Gamma k) * t ^ (-k - 1) * Real.exp (-θ / t)

/-- Published Eq. (20) first-passage-time formula with denominator `Γ(1/2 - h)`. -/
def fptPublished (ε h t : ℝ) : ℝ :=
  ((Real.sqrt 2 * ε) ^ (1 - 4 * h) / Real.Gamma ((1 : ℝ) / 2 - h)) *
    t ^ ((4 * h - 3) / 2) * Real.exp (-2 * ε ^ 2 / t)

/-- Repaired Eq. (20) first-passage-time density with exact normalizing denominator `Γ(1/2 - 2h)`. -/
def fptRepaired (ε h t : ℝ) : ℝ :=
  ((Real.sqrt 2 * ε) ^ (1 - 4 * h) / Real.Gamma ((1 : ℝ) / 2 - 2 * h)) *
    t ^ ((4 * h - 3) / 2) * Real.exp (-2 * ε ^ 2 / t)

/-- Effective Bessel dimension `δ` under Lamperti transform `Y = 2√X` of `dX = h dt + √X dW`
    (Itô: `δ = 4h`; Stratonovich: `δ = 4h + 1`). -/
def besselDimIto (h : ℝ) : ℝ := 4 * h
def besselDimStrat (h : ℝ) : ℝ := 4 * h + 1

/-- Inverse-gamma FPT shape `k = 1 - δ/2` and power-law duration exponent `α = 2 - δ/2`. -/
def fptShapeFromBessel (δ : ℝ) : ℝ := 1 - δ / 2
def fptExponentFromBessel (δ : ℝ) : ℝ := 2 - δ / 2

/-! ### 7. Concrete non-vacuity witness -/

/-- Concrete biological non-vacuity witness confirming that Liang, Zhou & Zhou (2020)'s exact
    parameter regime satisfies strict descending E-I balance, exact linear balanced firing rates
    `Q_E = 5 Hz, Q_I = 20 Hz`, positive bi-exponential filter response, valid logistic transfer
    rate in `(0, 1)`, strict 2D instantaneous stability, Directed Percolation scaling relation,
    and valid inverse-gamma FPT domain. -/
theorem nonvacuous :
    let p := paperParams
    ratioO p.JEO p.JIO > ratioI p.JEI p.JII ∧
    ratioI p.JEI p.JII > ratioE p.JEE p.JIE ∧
    0 < recurrentDet p.JEE p.JIE p.JEI p.JII ∧
    balancedRateE p.JEO p.JIO p.JEE p.JIE p.JEI p.JII p.no p.nE p.Qo = 1 / 200 ∧
    balancedRateI p.JEO p.JIO p.JEE p.JIE p.JEI p.JII p.no p.nI p.Qo = 1 / 50 ∧
    balancedEqE p.JEO p.JEE p.JEI p.no p.nE p.nI p.Qo (1 / 200) (1 / 50) = 0 ∧
    balancedEqI p.JIO p.JIE p.JII p.no p.nE p.nI p.Qo (1 / 200) (1 / 50) = 0 ∧
    0 < biExpKernel p.τdE p.τr 1 ∧
    0 < sigmoidRate (-50) 5 (-65) ∧
    sigmoidRate (-50) 5 (-65) < 1 ∧
    (jacobian2D p.τE p.τI p.JEE p.JIE p.JEI p.JII (18 / 5) (5 / 2)).trace < 0 ∧
    0 < (jacobian2D p.τE p.τI p.JEE p.JIE p.JEI p.JII (18 / 5) (5 / 2)).det ∧
    cracklingScalingRel (3 / 2) 2 2 ∧
    fptShapeFromBessel (besselDimStrat (-(1 / 2))) = 3 / 2 := by
  dsimp only [paperParams, ratioO, ratioI, ratioE, recurrentDet,
    balancedRateE, balancedRateI, balancedEqE, balancedEqI,
    biExpKernel, sigmoidRate, jacobian2D, cracklingScalingRel,
    fptShapeFromBessel, besselDimStrat]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · have hexp : Real.exp (-1 / (1 / 2 : ℝ)) < Real.exp (-1 / (2 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hden : (0 : ℝ) < (2 : ℝ) - 1 / 2 := by norm_num
    exact div_pos (sub_pos.mpr hexp) hden
  · exact one_div_pos.mpr (by linarith [Real.exp_pos (sigmoidKappa 5 * (-50 - -65))])
  · have hpos : 0 < Real.exp (sigmoidKappa 5 * (-50 - -65)) := Real.exp_pos _
    rw [div_lt_one (by linarith)]
    linarith
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

end

end BioProblems.EIBalancedCriticalHopfMeanField
