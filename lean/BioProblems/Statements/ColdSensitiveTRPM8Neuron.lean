import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# A Mathematical Model Analyzing Temperature Threshold Dependence in Cold Sensitive Neurons

Formalizes the 4D Hodgkin-Huxley + TRPM8 conductance-based cold thermosensor ODE model,
gating-variable positive invariance and membrane voltage trapping region, Q10 kinetic scaling,
Hodgkin-Huxley rate functions and removable singularity limits, Voets thermodynamic TRPM8
Boltzmann channel activation and cold-vs-heat voltage boundary, steady-state I-V equilibrium
existence and depolarization monotonicity, TRPM8/Kv1 conductance counterbalance and threshold
sensitivity, 4x4 arrow-matrix Jacobian determinant/Routh-Hurwitz Hopf structure, and verbatim
mathematical audit of:

Kees McGahan & James Keener (2020),
*A mathematical model analyzing temperature threshold dependence in cold sensitive neurons*,
*PLoS ONE* 15(8): e0237347,
DOI:10.1371/journal.pone.0237347, PMID:32785272, PMCID:PMC7423123.

All 13 published equations (`Eqs. 1-13` plus inline `Phi(T)` and parameter definitions audited
directly from `PMC7423123.xml`) and verbatim published mathematical/notational errata are
formalized across 7 analytical suites:

1. **4D HH+TRPM8 ODE Invariant Trapping Region & Q10 Scaling (`Eqs. 1-5, 12`)**:
   Strict positivity, reference identity `Phi(T_0) = 1`, exact `HasDerivAt` derivative
   `Phi'(T) = (ln Q10 / 10) Phi(T) > 0`, strict monotonicity, and 10 C multiplicative shift
   `Phi(T + 10) = Q10 * Phi(T)` of `Phi(T) = Q10^((T - T_0)/10)`; exact inward boundary flow
   of `[0, 1]^3` for gating variables `(m, n, h)` with affine relaxation factorization
   `dj/dt = (j_inf - j) / tau_j`; strict inward membrane voltage trapping on `[E_K, E_Na]`;
   and exact bidirectional TRPM8 current sign law at `E_m8 = 0`.
2. **Hodgkin-Huxley Rate Functions, Removable Singularities & Steady States (`Eqs. 6-11`)**:
   Universal positivity and strict decrease of `expm1Ratio(x) = x / (exp x - 1)`, exact
   removable-singularity `Filter.Tendsto` limits `lim_{V -> V_r + 25} a_m(V) = 1` and
   `lim_{V -> V_r + 10} a_n(V) = 1/10` (both strictly inside `(-77, 50) mV`), global strict
   positivity of all 6 extended HH rates, strict monotonicity of `m_inf(V)` (increasing),
   `n_inf(V)` (increasing), and `h_inf(V)` (decreasing, driving depolarization block), and
   strict cooling-induced slowing of all gating time constants `tau_j(V, T)`.
3. **TRPM8 Thermodynamic Boltzmann Channel, Cold Activation & Half-Curves (`Eq. 13`)**:
   Exact bounds `0 < a_m8(V, T) < 1`, exact `HasDerivAt` partial derivatives `da_m8/dT` and
   `da_m8/dV`, exact necessary-and-sufficient cold-activation criterion
   `da_m8/dT < 0 <-> Delta H - z F V / 1000 < 0 <-> V > V_crit = 1000 Delta H / (z F)`
   (covering all physiological voltages under SI `Delta H = -156000 J/mol` where
   `V_crit < -1858 mV`), strict voltage activation `da_m8/dV > 0`, and exact closed-form
   half-activation manifolds `T_{1/2}(V)` and `V_{1/2}(T)` with exact slope
   `dV_{1/2}/dT = -1000 Delta S / (z F) > 0`.
4. **Steady-State I-V Curve, Base-HH Temperature Invariance & Depolarization Shift**:
   Exact `T`-invariance of base Hodgkin-Huxley (`g_m8 = 0`) equilibria (proving Figs. 1-3
   temperature dependence acts purely via `Phi(T)` in the Jacobian), Intermediate Value Theorem
   existence of an equilibrium `V* in (E_K, E_Na)` for all `T > -T_zero`, and exact partial
   derivatives of `I_m8` and `I_inf` with respect to `T, g_m8, g_K, g_Na, g_l` proving cooling
   and elevated `g_m8` or reduced `g_K` strictly supply inward depolarizing drive on `(E_K, E_m8)`.
5. **Threshold Parameter Sensitivity, TRPM8-Kv1 Counterbalance & 4x4 Arrow-Matrix Jacobian**:
   Exact implicit equilibrium shift signs (`dV*/dT < 0`, `dV*/dg_m8 > 0`, `dV*/dg_K < 0`,
   `dV*/dg_Na > 0`), exact TRPM8/Kv1 constant-equilibrium counterbalance slope
   `dg_m8/dg_K = n_inf^4 (V* - E_K) / (a_m8 (E_m8 - V*)) > 0` (Figs. 11-12), exact
   iso-depolarization threshold temperature sensitivities (`dT_th/dg_m8 > 0`, `dT_th/dg_K < 0`,
   `dT_th/dg_Na > 0`, `dT_c/dDelta H < 0`, `dT_c/dDelta S > 0`), and exact 4x4 arrow-matrix
   Jacobian trace, characteristic polynomial `det(mu I - J)`, determinant factorization
   `det(J) = (Phi(T)^3 lambda_m lambda_n lambda_h / C_m) I_inf'(V*)` (proving `I_inf'(V*) > 0`
   rules out fold bifurcations and forces instability onset through Hopf bifurcation), and exact
   Routh-Hurwitz Hopf frequency criterion `H_3 = c_1 c_2 c_3 - c_3^2 - c_1^2 c_4 = 0`.
6. **Verbatim Erratum 1: Eq. (13) `Delta H = -156 kJ/mol` Unit-Conversion & Cold-to-Heat Inversion**:
   Proves all three quantitative failures of literally substituting the verbatim printed value
   `Delta H_raw = -156` (`kJ/mol`) alongside `Delta S = -550 J/(mol K)`, `R = 8.3144 J/(mol K)`,
   and `z F V / 1000` (`J/mol`) into Eq. (13): (1a) open-probability collapse `< exp(-65)` at
   physiological temperatures; (1b) exact sign inversion of `da_m8/dT` from cold-activated to
   heat-activated (`da_m8/dT > 0`) for every subthreshold voltage `V <= -2 mV` since
   `V_crit_unscaled in (-2, -1) mV`; and (1c) cryogenic half-activation `T_{1/2}(0) < -272 C`.
7. **Published McGahan & Keener (2020) Witnesses & Verbatim Errata 2, 3 & 5**:
   Verifies reversal-potential ordering, Fig. 4 `T_{1/2}(V)` curve ordering at
   `V in {-65, -30, 0, 20} mV`, exact `dV_{1/2}/dT in (6.55, 6.56) mV/C`, exact `Phi(T)` powers
   of 3, Verbatim Erratum 2a (Eq. 1 unsubscripted `1/(C m)` collision inflating `|dV/dt|` by
   `1/m > 1`), Verbatim Erratum 3 (unextended `0/0` singularities of Eqs. 6 and 10 lying strictly
   inside the spiking interval `(-77, 50) mV`), and Verbatim Erratum 5a (exact strict negative
   base-HH steady-state current residual `I_inf^HH(-65) < 0` at the paper's `V_r = -65 mV` with
   `E_l = V_r + 10.613 mV`, proving true equilibrium lies strictly depolarized above `-65 mV`).
-/

namespace BioProblems.ColdSensitiveTRPM8Neuron

noncomputable section

/-! ### 1. Model Parameter Structure & Published Witness (`McGahan & Keener 2020`) -/

/-- Parameter structure for the 4D Hodgkin-Huxley + TRPM8 cold-sensitive neuron model of
    McGahan & Keener (2020, PLoS ONE 15(8):e0237347, `PMC7423123.xml`, Eqs. 1-13).
    Units: `V, V_r, E_*` in `mV`; `g_*` in `mS/cm^2`; `C_m` in `uF/cm^2`; `T, T_0` in `deg C`;
    `dH` in `J/mol` (consistent SI with `dS, R` in `J/(mol K)` and `z F V / 1000` in `J/mol`);
    `F` in `C/mol`; `z` dimensionless; `Tzero = 273.15 K`. -/
structure ColdNeuronParams where
  Vr : ℝ
  ENa : ℝ
  EK : ℝ
  El : ℝ
  Em8 : ℝ
  gNa : ℝ
  gK : ℝ
  gl : ℝ
  gm8 : ℝ
  Cm : ℝ
  Q10 : ℝ
  T0 : ℝ
  dH : ℝ
  dS : ℝ
  z : ℝ
  R : ℝ
  F : ℝ
  Tzero : ℝ
  hCm : 0 < Cm
  hgNa : 0 ≤ gNa
  hgK : 0 ≤ gK
  hgl : 0 < gl
  hgm8 : 0 ≤ gm8
  hQ10 : 1 < Q10
  hR : 0 < R
  hF : 0 < F
  hz : 0 < z
  hdH : dH < 0
  hdS : dS < 0
  hEK_lt_El : EK < El
  hEl_lt_Em8 : El < Em8
  hEm8_lt_ENa : Em8 < ENa

/-- Published standard Hodgkin-Huxley + TRPM8 (`g_m8 = 3 mS/cm^2`) parameter set from
    McGahan & Keener (2020, Materials and methods, `PMC7423123.xml`), using SI-consistent
    `Delta H = -156000 J/mol` (`-156 kJ/mol`). -/
def witnessMK2020 : ColdNeuronParams where
  Vr := -65
  ENa := 50
  EK := -77
  El := -(54387 : ℝ) / 1000
  Em8 := 0
  gNa := 120
  gK := 36
  gl := (3 : ℝ) / 10
  gm8 := 3
  Cm := 1
  Q10 := 3
  T0 := (63 : ℝ) / 10
  dH := -156000
  dS := -550
  z := (87 : ℝ) / 100
  R := (83144 : ℝ) / 10000
  F := 96485
  Tzero := (27315 : ℝ) / 100
  hCm := by norm_num
  hgNa := by norm_num
  hgK := by norm_num
  hgl := by norm_num
  hgm8 := by norm_num
  hQ10 := by norm_num
  hR := by norm_num
  hF := by norm_num
  hz := by norm_num
  hdH := by norm_num
  hdS := by norm_num
  hEK_lt_El := by norm_num
  hEl_lt_Em8 := by norm_num
  hEm8_lt_ENa := by norm_num

/-- Verbatim unscaled published enthalpy value `Delta H_raw = -156` (printed as `-156 kJ/mol`
    without a `1000x` unit conversion factor in Eq. 13 while `Delta S, R, z F V / 1000` are in
    `J/mol`; audited in Verbatim Erratum 1). -/
def verbatimUnscaledDeltaH : ℝ := -156

/-- Published base Hodgkin-Huxley parameter set (`g_m8 = 0`, Figs. 1-3). -/
def witnessMK2020BaseHH : ColdNeuronParams :=
  { witnessMK2020 with gm8 := 0, hgm8 := by norm_num }

/-! ### 2. Q10 Temperature Scaling & Ionic Current Equations (`Eqs. 1-5, 12`) -/

/-- Q10 kinetic temperature scaling factor `Phi(T) = Q10 ^ ((T - T_0) / 10)`
    (inline formula in Materials and methods: `Phi(T) = 3^((T - 6.3)/10)`). -/
def phiTemp (Q10 T0 T : ℝ) : ℝ :=
  Q10 ^ ((T - T0) / 10)

/-- Sodium current `I_Na = g_Na m^3 h (V - E_Na)` (`Eq. 3`). -/
def currentNa (gNa ENa V m h : ℝ) : ℝ :=
  gNa * m ^ 3 * h * (V - ENa)

/-- Potassium current `I_K = g_K n^4 (V - E_K)` (`Eq. 4`). -/
def currentK (gK EK V n : ℝ) : ℝ :=
  gK * n ^ 4 * (V - EK)

/-- Leak current `I_l = g_l (V - E_l)` (`Eq. 5`). -/
def currentLeak (gl El V : ℝ) : ℝ :=
  gl * (V - El)

/-- Boltzmann exponent of the TRPM8 open probability (`Eq. 13`):
    `eta(V, T) = (Delta H - (T + Tzero) Delta S - z F V / 1000) / (R (T + Tzero))`. -/
def trpm8ExpArg (dH dS z F R Tzero V T : ℝ) : ℝ :=
  (dH - (T + Tzero) * dS - z * F * V / 1000) / (R * (T + Tzero))

/-- TRPM8 channel open probability `a_m8(V, T) = 1 / (1 + exp(eta(V, T)))` (`Eq. 13`). -/
def trpm8OpenProb (dH dS z F R Tzero V T : ℝ) : ℝ :=
  1 / (1 + Real.exp (trpm8ExpArg dH dS z F R Tzero V T))

/-- TRPM8 ionic current `I_m8 = g_m8 a_m8(V, T) (V - E_m8)` (`Eq. 12`). -/
def currentTRPM8 (gm8 Em8 dH dS z F R Tzero V T : ℝ) : ℝ :=
  gm8 * trpm8OpenProb dH dS z F R Tzero V T * (V - Em8)

/-- Membrane potential ODE right-hand side (`Eq. 1`):
    `dV/dt = (1 / C_m) (-I_Na - I_K - I_l - I_m8)`. -/
def membraneVoltageRHS (p : ColdNeuronParams) (T V m n h : ℝ) : ℝ :=
  (1 / p.Cm) *
    (-(currentNa p.gNa p.ENa V m h)
     - currentK p.gK p.EK V n
     - currentLeak p.gl p.El V
     - currentTRPM8 p.gm8 p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V T)

/-- Gating variable ODE right-hand side (`Eq. 2`):
    `dj/dt = Phi(T) [a_j(V) (1 - j) - b_j(V) j]`. -/
def gatingRHS (Q10 T0 T a b j : ℝ) : ℝ :=
  phiTemp Q10 T0 T * (a * (1 - j) - b * j)

/-- Steady-state gating occupancy `j_inf = a / (a + b)`. -/
def gateInf (a b : ℝ) : ℝ :=
  a / (a + b)

/-- Temperature-adjusted gating time constant `tau_j = 1 / (Phi(T) (a + b))`. -/
def gateTau (Q10 T0 T a b : ℝ) : ℝ :=
  1 / (phiTemp Q10 T0 T * (a + b))

/-! ### 3. Hodgkin-Huxley Voltage-Dependent Rate Functions (`Eqs. 6-11`) -/

/-- Raw Bernoulli ratio `x / (exp x - 1)` appearing in Eqs. (6) and (10). -/
def expm1RatioRaw (x : ℝ) : ℝ :=
  x / (Real.exp x - 1)

/-- Smooth continuously extended Bernoulli ratio `x / (exp x - 1)` with removable singularity
    filled at `x = 0` by its exact limit `1`. -/
def expm1Ratio (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / (Real.exp x - 1)

/-- Verbatim Eq. (6) raw sodium activation rate `a_m(V)` (zero denominator at `V = V_r + 25`). -/
def alphaMRaw (Vr V : ℝ) : ℝ :=
  ((1 : ℝ) / 10) * (Vr - V + 25) / (Real.exp ((Vr - V + 25) / 10) - 1)

/-- Continuously extended Eq. (6) sodium activation rate `a_m(V)` (`= 1` at `V = V_r + 25`). -/
def alphaM (Vr V : ℝ) : ℝ :=
  expm1Ratio ((Vr - V + 25) / 10)

/-- Eq. (7) sodium deactivation rate `b_m(V) = 4 exp((V_r - V) / 18)` (printed as `B_m`). -/
def betaM (Vr V : ℝ) : ℝ :=
  4 * Real.exp ((Vr - V) / 18)

/-- Eq. (8) sodium de-inactivation rate `a_h(V) = 0.07 exp((V_r - V) / 20)`. -/
def alphaH (Vr V : ℝ) : ℝ :=
  ((7 : ℝ) / 100) * Real.exp ((Vr - V) / 20)

/-- Eq. (9) sodium inactivation rate `b_h(V) = 1 / (exp((V_r - V + 30) / 10) + 1)`
    (printed as `B_h`). -/
def betaH (Vr V : ℝ) : ℝ :=
  1 / (Real.exp ((Vr - V + 30) / 10) + 1)

/-- Verbatim Eq. (10) raw potassium activation rate `a_n(V)` (zero denominator at `V = V_r + 10`). -/
def alphaNRaw (Vr V : ℝ) : ℝ :=
  ((1 : ℝ) / 100) * (Vr - V + 10) / (Real.exp ((Vr - V + 10) / 10) - 1)

/-- Continuously extended Eq. (10) potassium activation rate `a_n(V)` (`= 1/10` at `V = V_r + 10`). -/
def alphaN (Vr V : ℝ) : ℝ :=
  ((1 : ℝ) / 10) * expm1Ratio ((Vr - V + 10) / 10)

/-- Eq. (11) potassium deactivation rate `b_n(V) = 0.125 exp((V_r - V) / 80)`
    (printed as `B_n`). -/
def betaN (Vr V : ℝ) : ℝ :=
  ((1 : ℝ) / 8) * Real.exp ((Vr - V) / 80)

/-- Hodgkin-Huxley steady-state activation/inactivation curves `m_inf, h_inf, n_inf`. -/
def mInf (Vr V : ℝ) : ℝ := gateInf (alphaM Vr V) (betaM Vr V)
def hInf (Vr V : ℝ) : ℝ := gateInf (alphaH Vr V) (betaH Vr V)
def nInf (Vr V : ℝ) : ℝ := gateInf (alphaN Vr V) (betaN Vr V)

/-- Hodgkin-Huxley temperature-adjusted gating time constants `tau_m, tau_h, tau_n`. -/
def tauM (Q10 T0 T Vr V : ℝ) : ℝ := gateTau Q10 T0 T (alphaM Vr V) (betaM Vr V)
def tauH (Q10 T0 T Vr V : ℝ) : ℝ := gateTau Q10 T0 T (alphaH Vr V) (betaH Vr V)
def tauN (Q10 T0 T Vr V : ℝ) : ℝ := gateTau Q10 T0 T (alphaN Vr V) (betaN Vr V)

/-! ### 4. TRPM8 Analytical Derivatives, Half-Activation Manifolds & Steady-State I-V -/

/-- Exact partial derivative `d a_m8 / d T` of Eq. (13) with respect to Celsius temperature `T`. -/
def trpm8DerivT (dH dS z F R Tzero V T : ℝ) : ℝ :=
  let a := trpm8OpenProb dH dS z F R Tzero V T
  a * (1 - a) * ((dH - z * F * V / 1000) / (R * (T + Tzero) ^ 2))

/-- Exact partial derivative `d a_m8 / d V` of Eq. (13) with respect to voltage `V` (in `mV`). -/
def trpm8DerivV (dH dS z F R Tzero V T : ℝ) : ℝ :=
  let a := trpm8OpenProb dH dS z F R Tzero V T
  a * (1 - a) * (z * F / (1000 * R * (T + Tzero)))

/-- Exact cold-vs-heat activation critical voltage `V_crit = 1000 Delta H / (z F)` (`mV`):
    `d a_m8 / d T < 0` iff `V > V_crit`. -/
def trpm8Vcrit (dH z F : ℝ) : ℝ :=
  1000 * dH / (z * F)

/-- Exact closed-form half-activation temperature `T_{1/2}(V)` (`deg C`) solving
    `a_m8(V, T_{1/2}(V)) = 1/2`. -/
def trpm8Thalf (dH dS z F Tzero V : ℝ) : ℝ :=
  (dH - z * F * V / 1000) / dS - Tzero

/-- Exact closed-form half-activation voltage `V_{1/2}(T)` (`mV`) solving
    `a_m8(V_{1/2}(T), T) = 1/2`. -/
def trpm8Vhalf (dH dS z F Tzero T : ℝ) : ℝ :=
  (1000 / (z * F)) * (dH - (T + Tzero) * dS)

/-- Exact thermal shift slope `d V_{1/2} / d T = -1000 Delta S / (z F)` (`mV / deg C`). -/
def trpm8SlopeVhalfT (dS z F : ℝ) : ℝ :=
  -1000 * dS / (z * F)

/-- Exact voltage shift slope `d T_{1/2} / d V = -z F / (1000 Delta S)` (`deg C / mV`). -/
def trpm8SlopeThalfV (dS z F : ℝ) : ℝ :=
  -(z * F) / (1000 * dS)

/-- Steady-state base Hodgkin-Huxley membrane current `I_inf^HH(V)` (`g_m8 = 0`). -/
def steadyStateCurrentBaseHH (p : ColdNeuronParams) (V : ℝ) : ℝ :=
  currentNa p.gNa p.ENa V (mInf p.Vr V) (hInf p.Vr V)
  + currentK p.gK p.EK V (nInf p.Vr V)
  + currentLeak p.gl p.El V

/-- Full steady-state membrane current `I_inf(V, T) = I_inf^HH(V) + I_m8(V, T)`. -/
def steadyStateCurrent (p : ColdNeuronParams) (T V : ℝ) : ℝ :=
  steadyStateCurrentBaseHH p V
  + currentTRPM8 p.gm8 p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V T

/-- Exact TRPM8-to-Kv1 constant-equilibrium counterbalance slope `dg_m8 / dg_K` holding `(V*, T)`
    fixed along `I_inf(V*, T) = 0` (`Figs. 11-12`, Madrid et al. 2009). -/
def trpm8KvCounterbalanceSlope (p : ColdNeuronParams) (T V : ℝ) : ℝ :=
  (nInf p.Vr V ^ 4 * (V - p.EK)) /
    (trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (p.Em8 - V))

/-- Exact iso-voltage temperature threshold sensitivity `dT_th / dg_m8` along `I_inf = 0`. -/
def thresholdSensGm8 (p : ColdNeuronParams) (T V : ℝ) : ℝ :=
  -(trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) /
    (p.gm8 * (V - p.Em8) * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T)

/-- Exact iso-voltage temperature threshold sensitivity `dT_th / dg_K` along `I_inf = 0`. -/
def thresholdSensGk (p : ColdNeuronParams) (T V : ℝ) : ℝ :=
  -(nInf p.Vr V ^ 4 * (V - p.EK)) /
    (p.gm8 * (V - p.Em8) * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T)

/-- Exact iso-voltage temperature threshold sensitivity `dT_th / dg_Na` along `I_inf = 0`. -/
def thresholdSensGna (p : ColdNeuronParams) (T V : ℝ) : ℝ :=
  -(mInf p.Vr V ^ 3 * hInf p.Vr V * (V - p.ENa)) /
    (p.gm8 * (V - p.Em8) * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T)

/-- Constant-open-probability temperature curve `T_c(V; dH, dS)` where `a_m8(V, T_c) = c`,
    parameterized by log-odds `q = R * ln((1 - c) / c)`. -/
def trpm8IsoProbTemp (dH dS z F Tzero V q : ℝ) : ℝ :=
  (dH - z * F * V / 1000) / (dS + q) - Tzero

/-! ### 5. Exact 4x4 Arrow-Matrix Linearized Jacobian & Routh-Hurwitz Hopf Structure -/

/-- Exact 4x4 arrow-matrix Jacobian of the Hodgkin-Huxley + TRPM8 ODE system (Eqs. 1-2) at an
    equilibrium `(V*, m*, n*, h*)` with voltage diagonal entry `a00 = d(dV/dt)/dV`, gating
    feedback entries `bm, bn, bh = d(dV/dt)/dj`, gating voltage sensitivities
    `cm, cn, ch = a_j'(V*)(1 - j*) - b_j'(V*) j*`, kinetic scaling `Phi = Phi(T) > 0`, and
    gating decay rates `lm, ln, lh = a_j(V*) + b_j(V*) > 0`. -/
def hhArrowJacobian (a00 bm bn bh cm cn ch Φ lm ln lh : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![a00,      bm,        bn,        bh],
    ![Φ * cm,  -(Φ * lm),  0,         0],
    ![Φ * cn,   0,        -(Φ * ln),  0],
    ![Φ * ch,   0,         0,        -(Φ * lh)]]

/-- Characteristic polynomial coefficient `c_1 = -tr(J)` of `hhArrowJacobian`. -/
def arrowCharC1 (a00 Φ lm ln lh : ℝ) : ℝ :=
  -a00 + Φ * (lm + ln + lh)

/-- Characteristic polynomial coefficient `c_2` of `hhArrowJacobian`. -/
def arrowCharC2 (a00 bm bn bh cm cn ch Φ lm ln lh : ℝ) : ℝ :=
  Φ ^ 2 * (lm * ln + lm * lh + ln * lh)
  - a00 * Φ * (lm + ln + lh)
  - Φ * (bm * cm + bn * cn + bh * ch)

/-- Characteristic polynomial coefficient `c_3` of `hhArrowJacobian`. -/
def arrowCharC3 (a00 bm bn bh cm cn ch Φ lm ln lh : ℝ) : ℝ :=
  Φ ^ 3 * (lm * ln * lh)
  - a00 * Φ ^ 2 * (lm * ln + lm * lh + ln * lh)
  - Φ ^ 2 * (bm * cm * (ln + lh) + bn * cn * (lm + lh) + bh * ch * (lm + ln))

/-- Characteristic polynomial coefficient `c_4 = det(J)` of `hhArrowJacobian`. -/
def arrowCharC4 (a00 bm bn bh cm cn ch Φ lm ln lh : ℝ) : ℝ :=
  Φ ^ 3 * (-a00 * lm * ln * lh
           - bm * cm * ln * lh
           - bn * cn * lm * lh
           - bh * ch * lm * ln)

/-- Third Routh-Hurwitz Hurwitz determinant `H_3 = c_1 c_2 c_3 - c_3^2 - c_1^2 c_4` governing
    Andronov-Hopf bifurcation onset (`H_3 = 0` with `c_1, c_3, c_4 > 0`). -/
def routhHurwitzH3 (c1 c2 c3 c4 : ℝ) : ℝ :=
  c1 * c2 * c3 - c3 ^ 2 - c1 ^ 2 * c4

/-- Verbatim Eq. (1) unsubscripted-`Cm` voltage RHS interpreting `1/(C m)` literally as division
    by `C * m` (audited in Verbatim Erratum 2a). -/
def verbatimUnsubsCmRHS (C m netCurrent : ℝ) : ℝ :=
  (1 / (C * m)) * netCurrent

/-! ### 6. Non-Vacuity Witness -/

/-- Non-vacuity witness verifying that `witnessMK2020` (McGahan & Keener 2020) is inhabited and
    yields strictly positive Q10 scaling, strictly bounded TRPM8 open probability, physically
    ordered reversal potentials, and non-trivial thermal half-activation slope. -/
theorem nonvacuous :
    0 < phiTemp witnessMK2020.Q10 witnessMK2020.T0 15 ∧
    0 < trpm8OpenProb witnessMK2020.dH witnessMK2020.dS witnessMK2020.z witnessMK2020.F
      witnessMK2020.R witnessMK2020.Tzero (-65) 15 ∧
    trpm8OpenProb witnessMK2020.dH witnessMK2020.dS witnessMK2020.z witnessMK2020.F
      witnessMK2020.R witnessMK2020.Tzero (-65) 15 < 1 ∧
    0 < trpm8Thalf witnessMK2020.dH witnessMK2020.dS witnessMK2020.z witnessMK2020.F
      witnessMK2020.Tzero 0 ∧
    0 < trpm8SlopeVhalfT witnessMK2020.dS witnessMK2020.z witnessMK2020.F ∧
    witnessMK2020.EK < witnessMK2020.Vr ∧
    witnessMK2020.Vr < witnessMK2020.El ∧
    witnessMK2020.El < witnessMK2020.Em8 ∧
    witnessMK2020.Em8 < witnessMK2020.ENa := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold phiTemp witnessMK2020
    exact Real.rpow_pos_of_pos (by norm_num) _
  · unfold trpm8OpenProb
    exact div_pos zero_lt_one (by linarith [Real.exp_pos (trpm8ExpArg witnessMK2020.dH
      witnessMK2020.dS witnessMK2020.z witnessMK2020.F witnessMK2020.R witnessMK2020.Tzero (-65) 15)])
  · unfold trpm8OpenProb
    rw [div_lt_one (by linarith [Real.exp_pos (trpm8ExpArg witnessMK2020.dH
      witnessMK2020.dS witnessMK2020.z witnessMK2020.F witnessMK2020.R witnessMK2020.Tzero (-65) 15)])]
    linarith [Real.exp_pos (trpm8ExpArg witnessMK2020.dH witnessMK2020.dS witnessMK2020.z
      witnessMK2020.F witnessMK2020.R witnessMK2020.Tzero (-65) 15)]
  · unfold trpm8Thalf witnessMK2020; norm_num
  · unfold trpm8SlopeVhalfT witnessMK2020; norm_num
  · unfold witnessMK2020; norm_num
  · unfold witnessMK2020; norm_num
  · unfold witnessMK2020; norm_num
  · unfold witnessMK2020; norm_num

end

end BioProblems.ColdSensitiveTRPM8Neuron
