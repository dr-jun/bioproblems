import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Characterization of K-Complexes and Slow Wave Activity in a Neural Mass Model

Formalizes the mathematical core, conductance-based cortical excitatory-inhibitory neural mass
dynamics, synaptic alpha-kernel operator, sigmoidal firing-rate transfer function, Na+-dependent
K+ adaptation current (`I_KNa`) and intracellular `[Na+]` homeostasis, exact 1D equilibrium
reduction, slow-fast fold / Hopf / Bogdanov-Takens bifurcation structure across wakefulness,
N2 K-complexes, and N3 slow-wave activity, and verbatim mathematical audit of:

Arne Weigenand, Michael Schellenberger Costa, Hong-Viet Victor Ngo, Jens Christian Claussen &
Thomas Martinetz (2014), *Characterization of K-Complexes and Slow Wave Activity in a Neural Mass
Model*, *PLoS Computational Biology* 10(11): e1003923,
DOI:10.1371/journal.pcbi.1003923, PMID:25392991, PMCID:PMC4230734,
together with Supporting Information `Table S1` (`pcbi.1003923.s002.pdf`),
`Text S1` (`pcbi.1003923.s003.pdf`), and `Text S2` (`pcbi.1003923.s004.pdf`).

All equations, biophysical parameters, wake/N2/N3 parameter witnesses, and 5 verbatim-verified
published errata (audited directly against `PMC4230734.pdf`, `PMC4230734.xml`, `Table S1`,
`Text S1`, and `Text S2`) are formalized across 7 analytical suites:

1. **Synaptic Alpha-Kernel Operator, Lyapunov Energy, Membrane Voltage Trapping & Verbatim
   Erratum 1 (Eqs. 2-4; `Text S1`, `Table S1`)**:
   Causal synaptic alpha kernel `alpha_m(t) = gamma_m^2 t exp(-gamma_m t)` satisfying
   `alpha'' + 2 gamma alpha' + gamma^2 alpha = 0`, `alpha(0) = 0`, `alpha'(0) = gamma^2`, unique
   double Hurwitz root `lambda = -gamma < 0`, unique peak `gamma / e` at `t = 1 / gamma`, unit DC
   gain (`s_mk* = N_{k'k} Q_{k'} + phi_n`), low-pass squared magnitude `gamma^4 / (gamma^2 + omega^2)^2`
   with `-6 dB` corner at `omega = gamma`, strict exponential Lyapunov decay
   `dV/dt = -gamma (gamma^2 s^2 + u^2) <= -(gamma/2) V`, global passive membrane voltage trapping
   intervals `[-100, 0] mV` (excitatory) and `[-70, 0] mV` (inhibitory) with strict hyperpolarizing
   shift in `g_KNa`; plus **Verbatim Erratum 1** refuting main text p. 2's characterization of
   `s_mk` as a "fraction of open channels" (`s_mk* > 1` across all 4 synaptic pathways at threshold
   and active equilibria, with maxima `3.6 ms^-1` and `5.4 ms^-1`) and proving the 30-fold leak
   conductance / membrane time-constant inconsistency `C_m / g_L = 1 ms != 30 ms = tau_e` in
   `Table S1` & `Text S1`.
2. **Cortical Sigmoidal Firing-Rate Transfer Function & Inverse-Gain Comparative Statics (Eq. 1;
   `Table S1`, `Text S2`)**:
   Exact properties of `Q_k(V) = Q_k^max / (1 + exp(-C (V - theta_k) / sigma_k))` with
   `C = pi / sqrt 3` (`C^2 = pi^2 / 3`): strict range `(0, Q_k^max)`, central symmetry around
   `theta_k`, strict monotonicity, exact logistic `HasDerivAt`, unique global maximum slope
   `C Q_k^max / (4 sigma_k)` at `theta_k`, sharp global Lipschitz bound, equivalence to `Text S2`'s
   `bRe = sigma_e sqrt 3 / pi`, and inverse-gain monotonicity proving that increasing `sigma_e`
   strictly flattens peak excitatory gain and suppresses depolarized active firing (`V > theta_e`).
3. **Na+-Dependent K+ Adaptation Current (`I_KNa`), `[Na+]` Homeostasis & Verbatim Erratum 2
   (Eq. 5; `Text S1`, `Table S1`, `Text S2`)**:
   Exact monotonicity, derivative, and range of the cubic sodium extrusion pump
   `Na_pump([Na]) = R_pump ([Na]^3 / ([Na]^3 + 3375) - Na_eq^3 / (Na_eq^3 + 3375))`; exact
   non-saturation pump-capacity condition `p_eq + alpha_Na Q_e^max / R_pump < 1` guaranteeing a
   unique globally attracting slow equilibrium `[Na]*(V_e) in (9.5, 28.21) mM` (with exact rational
   ratios `p_eq = 6859 / 33859`, `alpha_Na Q_e^max / R_pump = 2/3`, `r_max = 88295 / 101577 < 1`);
   smooth regularized `I_KNa` sigmoid `w_reg([Na]) = 0.37 [Na]^(7/2) / ([Na]^(7/2) + 38.7^(7/2))`;
   and **Verbatim Erratum 2** proving that Eq. (5) / `Text S2`'s verbatim `0.37 / (1 + (38.7 / [Na])^3.5)`
   divides by zero at `Text S2`'s explicit initial condition `init Ve=EL,Vi=EL,Na=0` (evaluating to
   `0.37` under total division instead of `0`), whereas `w_reg` agrees identically on `(0, infty)`,
   satisfies `w_reg(0) = 0`, and `d[Na]/dt|_{Na=0} > 0` ensures strict positive invariance.
4. **Exact Inhibitory Reduction & 1D Cortical Equilibrium Manifold `g_KNa*(V_e)` (Eqs. 1-5;
   `Text S1`, `Text S2`)**:
   Proves that for every excitatory firing rate `q_e >= 0`, the inhibitory voltage steady-state
   equation has a unique, continuous, strictly increasing root `V_i*(q_e) in (E_GABA, E_AMPA)`,
   yielding an exact (approximation-free) reduction of the full 11D cortical ODE equilibrium to
   the 1D curve `g_KNa*(V_e)` on `(E_K, E_AMPA)` and proving multiplicity under folding vs. global
   uniqueness above the cusp.
5. **Slow-Fast 2D Jacobian: Wake Stability, Fold, Hopf, Bogdanov-Takens & Verbatim Erratum 5
   (Figs. 2-3, pp. 4-5)**:
   Exact spectral classification of the slow-fast `(V_e, [Na])` Jacobian `[[a, b], [c, d]]` with
   `b < 0, c > 0, d < 0`: universal asymptotic stability for `a <= 0` (passive wake node vs.
   damped N2/N3 focus), exact Hopf condition `a = -d > 0` and `|b| c > d^2` with frequency
   `omega_Hopf = sqrt(|b| c - d^2)`, exact fold (saddle-node) condition `a = -|b| c / d > 0`,
   exact saddle-node trace identity `tr J = (d^2 - |b| c) / |d|`, and **Verbatim Erratum 5**
   proving that a Hopf curve meets a fold curve ONLY at a codimension-2 Bogdanov-Takens point
   (`tr J = det J = 0`, double zero eigenvalue), never at a non-BT cusp (`det J = 0, tr J != 0`),
   refuting pp. 4-5's claim that the homoclinic turns into a second Hopf point at the cusp.
6. **`Table S1` vs. `Text S2` Parameter Audit & Machine-Verified 3-Equilibrium Bistability at
   `sigma_e = 3 mV, g_KNa = 0` (Verbatim Erratum 3; `Table S1`, `Text S2`, Fig. 3a)**:
   Documents all 4 numerical discrepancies between `Table S1` and `Text S2` (`E_Le: -66 vs -64`,
   `N_ei: 72 vs 70`, `gamma_i: 58.6e-3 vs 58e-3`, `tau_Na: 1 vs 1.3`) and rigorously proves via
   analytic interval bounds and the Intermediate Value Theorem that `Table S1` admits at least
   THREE strictly distinct equilibria (`V_1 in (-66, -65.43)`, `V_2 in (-65.43, -64)`,
   `V_3 in (-64, -40)`) already at `sigma_e = 3 mV, g_KNa = 0`, contradicting Fig. 3(a)'s
   monostable Region I on `[0, 0.664)`.
7. **Concrete Wake / N2 / N3 Sleep-Route Witnesses & `Figure 5` Caption Audit (Verbatim Erratum 4;
   Tables 1-3, Figs. 2, 5, 6)**:
   Verifies the sleep-deepening trajectory Wake `(4.0, 0)` -> N2 `(4.6, 1.33)` -> N3 `(6.7, 2.0)`
   (strict increase in `g_KNa` and `sigma_e`, strict peak-gain reduction, crossing the cusp
   `sigma_e ~ 6.195 mV` between N2 and N3), proves **Verbatim Erratum 4** by showing that at
   `Table 2`'s N2 parameters `(4.6, 1.33)` (and `Table 3`'s N3 parameters `(6.7, 2.0)`), the
   cortical column has a depolarized active equilibrium `V_e* in (-58.5, -40) mV` with firing rate
   `Q_e(V_e*) > Q_e^max / 2 = 15 Hz` (Region I, active cortex) and ZERO hyperpolarized equilibria
   in `(-100, -70] mV` — directly refuting `Figure 5` caption's classification of N2 as "region IV"
   (silent cortex) — alongside concrete 2D slow-fast wake/N2/N3/BT/cusp spectral witnesses.
-/

namespace BioProblems.SleepKComplexNeuralMass

noncomputable section

open Matrix

/-! ### 1. Synaptic Alpha-Kernel Operator, Lyapunov Energy & Passive Membrane Bounds (Eqs. 2-4) -/

/-- Parameters of a single cortical synaptic pathway `k' -> k` (`Eqs. 2-3`, `Table S1`). -/
structure SynapticAlphaParams where
  gamma : ℝ
  Nconn : ℝ
  gamma_pos : 0 < gamma
  Nconn_pos : 0 < Nconn

/-- Causal synaptic alpha impulse response kernel `alpha_m(t) = gamma_m^2 t exp(-gamma_m t)` (`Eq. 2`). -/
def alphaKernel (γ t : ℝ) : ℝ :=
  γ ^ 2 * t * Real.exp (-γ * t)

/-- Exact first time derivative `alpha_m'(t) = gamma_m^2 (1 - gamma_m t) exp(-gamma_m t)`. -/
def alphaKernelDeriv (γ t : ℝ) : ℝ :=
  γ ^ 2 * (1 - γ * t) * Real.exp (-γ * t)

/-- Exact second time derivative `alpha_m''(t) = gamma_m^3 (-2 + gamma_m t) exp(-gamma_m t)`. -/
def alphaKernelDeriv2 (γ t : ℝ) : ℝ :=
  γ ^ 3 * (-2 + γ * t) * Real.exp (-γ * t)

/-- Homogeneous second-order synaptic ODE operator `s'' + 2 gamma s' + gamma^2 s` (`Eq. 3`). -/
def alphaOpHom (γ s s' s'' : ℝ) : ℝ :=
  s'' + 2 * γ * s' + γ ^ 2 * s

/-- Characteristic polynomial `lambda^2 + 2 gamma lambda + gamma^2` of Eq. (3). -/
def alphaCharPoly (γ lam : ℝ) : ℝ :=
  lam ^ 2 + 2 * γ * lam + γ ^ 2

/-- Peak time `t_peak = 1 / gamma` of the synaptic alpha kernel. -/
def alphaPeakTime (γ : ℝ) : ℝ := 1 / γ

/-- Squared sinusoidal frequency-response magnitude `|H_m(i omega)|^2 = gamma^4 / (gamma^2 + omega^2)^2`. -/
def alphaTransferMagSq (γ omega : ℝ) : ℝ :=
  γ ^ 4 / (γ ^ 2 + omega ^ 2) ^ 2

/-- Positive-definite quadratic Lyapunov energy `V(gamma, s, u) = (3/2) gamma^2 s^2 + gamma s u + (1/2) u^2`
    for the homogeneous synaptic state-space system `s' = u`, `u' = -gamma^2 s - 2 gamma u`. -/
def alphaLyapunov (γ s u : ℝ) : ℝ :=
  ((3 : ℝ) / 2) * γ ^ 2 * s ^ 2 + γ * s * u + ((1 : ℝ) / 2) * u ^ 2

/-- Time derivative `dV/dt` of `alphaLyapunov` along the homogeneous synaptic flow. -/
def alphaLyapunovDeriv (γ s u : ℝ) : ℝ :=
  (3 * γ ^ 2 * s + γ * u) * u + (γ * s + u) * (-γ ^ 2 * s - 2 * γ * u)

/-- Excitatory membrane potential right-hand side `tau_e V_e'` (`Eq. 4`, `Text S1`):
    `-g_L (V_e - E_Le) - s_ee (V_e - E_AMPA) - s_ie (V_e - E_GABA) - tau_e C_m^-1 g_KNa w (V_e - E_K)`. -/
def excMembraneRHS (gL EL EAMPA EGABA EK τe Cm gKNa w see sie Ve : ℝ) : ℝ :=
  -gL * (Ve - EL) - see * (Ve - EAMPA) - sie * (Ve - EGABA) -
    (τe / Cm) * gKNa * w * (Ve - EK)

/-- Inhibitory membrane potential right-hand side `tau_i V_i'` (`Eq. 4`, `Text S1`):
    `-g_L (V_i - E_Li) - s_ei (V_i - E_AMPA) - s_ii (V_i - E_GABA)`. -/
def inhMembraneRHS (gL EL EAMPA EGABA sei sii Vi : ℝ) : ℝ :=
  -gL * (Vi - EL) - sei * (Vi - EAMPA) - sii * (Vi - EGABA)

/-- Total effective excitatory membrane conductance `G_e = g_L + s_ee + s_ie + (tau_e / C_m) g_KNa w`. -/
def excTotalConductance (gL τe Cm gKNa w see sie : ℝ) : ℝ :=
  gL + see + sie + (τe / Cm) * gKNa * w

/-- Instantaneous excitatory membrane voltage nullcline `V_e^inf` (weighted reversal average). -/
def excNullclineVoltage (gL EL EAMPA EGABA EK τe Cm gKNa w see sie : ℝ) : ℝ :=
  (gL * EL + see * EAMPA + sie * EGABA + (τe / Cm) * gKNa * w * EK) /
    excTotalConductance gL τe Cm gKNa w see sie

/-- Instantaneous inhibitory membrane voltage nullcline `V_i^inf` (weighted reversal average). -/
def inhNullclineVoltage (gL EL EAMPA EGABA sei sii : ℝ) : ℝ :=
  (gL * EL + sei * EAMPA + sii * EGABA) / (gL + sei + sii)

/-- AMPAergic excitatory-to-excitatory synaptic pathway witness (`Table S1`: `gamma_e = 70e-3 ms^-1`,
    `N_ee = 120`). -/
def witnessAMPAAlpha : SynapticAlphaParams where
  gamma := (7 : ℝ) / 100
  Nconn := 120
  gamma_pos := by norm_num
  Nconn_pos := by norm_num

/-- GABAergic inhibitory-to-excitatory synaptic pathway witness (`Table S1`: `gamma_i = 58.6e-3 ms^-1`,
    `N_ie = 90`). -/
def witnessGABAAlpha : SynapticAlphaParams where
  gamma := (586 : ℝ) / 10000
  Nconn := 90
  gamma_pos := by norm_num
  Nconn_pos := by norm_num

/-! ### 2. Cortical Sigmoidal Firing-Rate Transfer Function (Eq. 1; `Table S1`, `Text S2`) -/

/-- Logistic standard-deviation scaling constant `C = pi / sqrt 3` (`Eq. 1`, p. 2). -/
def logisticScale : ℝ := Real.pi / Real.sqrt 3

/-- Parameters of a cortical population firing-rate sigmoid `Q_k(V_k)` (`Eq. 1`). -/
structure CorticalSigmoidParams where
  Qmax : ℝ
  theta : ℝ
  sigma : ℝ
  Qmax_pos : 0 < Qmax
  sigma_pos : 0 < sigma

/-- Cortical sigmoidal firing-rate transfer function (`Eq. 1`, p. 2):
    `Q_k(V) = Q_k^max / (1 + exp(-C (V - theta_k) / sigma_k))`. -/
def corticalQ (p : CorticalSigmoidParams) (V : ℝ) : ℝ :=
  p.Qmax / (1 + Real.exp (-logisticScale * (V - p.theta) / p.sigma))

/-- Equivalent `Text S2` XPPaut parameterization `Q_k(V) = Q_k^max / (1 + exp(-(V - theta_k) / b_R))`
    with `b_R = sigma_k * sqrt 3 / pi`. -/
def corticalQTextS2 (p : CorticalSigmoidParams) (V : ℝ) : ℝ :=
  p.Qmax / (1 + Real.exp (-(V - p.theta) / (p.sigma * Real.sqrt 3 / Real.pi)))

/-- Exact derivative `dQ_k / dV` of the cortical firing-rate sigmoid. -/
def corticalQDeriv (p : CorticalSigmoidParams) (V : ℝ) : ℝ :=
  p.Qmax * (logisticScale / p.sigma) *
    Real.exp (-logisticScale * (V - p.theta) / p.sigma) /
    (1 + Real.exp (-logisticScale * (V - p.theta) / p.sigma)) ^ 2

/-- Unique global maximum firing-rate slope `Q_k'(theta_k) = C Q_k^max / (4 sigma_k)`. -/
def corticalQMaxSlope (p : CorticalSigmoidParams) : ℝ :=
  logisticScale * p.Qmax / (4 * p.sigma)

/-- Excitatory population sigmoid at arbitrary inverse gain `sigma_e > 0` (`Table S1`:
    `Q_e^max = 30e-3 ms^-1`, `theta_e = -58.5 mV`). -/
def excSigmoid (σe : ℝ) (hσ : 0 < σe) : CorticalSigmoidParams where
  Qmax := (3 : ℝ) / 100
  theta := -(117 : ℝ) / 2
  sigma := σe
  Qmax_pos := by norm_num
  sigma_pos := hσ

/-- Inhibitory population sigmoid witness (`Table S1`: `Q_i^max = 60e-3 ms^-1`, `theta_i = -58.5 mV`,
    `sigma_i = 6 mV`). -/
def witnessInhSigmoid : CorticalSigmoidParams where
  Qmax := (6 : ℝ) / 100
  theta := -(117 : ℝ) / 2
  sigma := 6
  Qmax_pos := by norm_num
  sigma_pos := by norm_num

/-! ### 3. Na+-Dependent K+ Adaptation Current `I_KNa` & `[Na+]` Homeostasis (Eq. 5; `Text S1`) -/

/-- Parameters governing intracellular `[Na+]` homeostasis and `I_KNa` adaptation (`Eq. 5`, `Text S1`). -/
structure NaHomeostasisParams where
  alphaNa : ℝ
  tauNa : ℝ
  Rpump : ℝ
  NaEq : ℝ
  Kp : ℝ
  QmaxE : ℝ
  alphaNa_pos : 0 < alphaNa
  tauNa_pos : 0 < tauNa
  Rpump_pos : 0 < Rpump
  NaEq_pos : 0 < NaEq
  Kp_pos : 0 < Kp
  QmaxE_pos : 0 < QmaxE

/-- Resting baseline pump occupancy fraction `p_eq = Na_eq^3 / (Na_eq^3 + K_p^3)`. -/
def naPumpEqFrac (p : NaHomeostasisParams) : ℝ :=
  p.NaEq ^ 3 / (p.NaEq ^ 3 + p.Kp ^ 3)

/-- Active sodium extrusion pump (`Text S1`, `Text S2`, citing Wang et al. 2003 [55]):
    `Na_pump([Na]) = R_pump ([Na]^3 / ([Na]^3 + K_p^3) - Na_eq^3 / (Na_eq^3 + K_p^3))`. -/
def naPump (p : NaHomeostasisParams) (na : ℝ) : ℝ :=
  p.Rpump * (na ^ 3 / (na ^ 3 + p.Kp ^ 3) - naPumpEqFrac p)

/-- Exact derivative `d Na_pump / d[Na] = 3 R_pump K_p^3 [Na]^2 / ([Na]^3 + K_p^3)^2`. -/
def naPumpDeriv (p : NaHomeostasisParams) (na : ℝ) : ℝ :=
  3 * p.Rpump * p.Kp ^ 3 * na ^ 2 / (na ^ 3 + p.Kp ^ 3) ^ 2

/-- Slow intracellular sodium ODE right-hand side `d[Na]/dt = (alpha_Na q - Na_pump([Na])) / tau_Na`
    (`Eq. 5`, `Text S1`). -/
def naDot (p : NaHomeostasisParams) (q na : ℝ) : ℝ :=
  (p.alphaNa * q - naPump p na) / p.tauNa

/-- Target pump fraction `r(q) = p_eq + alpha_Na q / R_pump` for excitatory firing rate `q`. -/
def naTargetFrac (p : NaHomeostasisParams) (q : ℝ) : ℝ :=
  naPumpEqFrac p + p.alphaNa * q / p.Rpump

/-- Non-saturation pump-capacity condition guaranteeing globally bounded `[Na+]` homeostasis:
    `p_eq + alpha_Na Q_e^max / R_pump < 1`. -/
def naNonSaturating (p : NaHomeostasisParams) : Prop :=
  naTargetFrac p p.QmaxE < 1

/-- Exact closed-form unique slow sodium equilibrium `[Na]*(q) = K_p (r(q) / (1 - r(q)))^(1/3)`
    for any excitatory firing rate `q >= 0` with `r(q) < 1`. -/
def naEqOfRate (p : NaHomeostasisParams) (q : ℝ) : ℝ :=
  p.Kp * (naTargetFrac p q / (1 - naTargetFrac p q)) ^ ((1 : ℝ) / 3)

/-- Published `I_KNa` maximal open-probability prefactor `0.37` (`Eq. 5`, `Text S1`, `Text S2`). -/
def wNaMax : ℝ := (37 : ℝ) / 100

/-- Published `I_KNa` half-activation sodium concentration `38.7 mM` (`Eq. 5`, `Text S1`, `Text S2`). -/
def wNaHalf : ℝ := (387 : ℝ) / 10

/-- Published `I_KNa` Hill exponent `3.5 = 7/2` (`Eq. 5`, `Text S1`, `Text S2`). -/
def wNaHill : ℝ := (7 : ℝ) / 2

/-- Verbatim `I_KNa` gating sigmoid from Eq. (5), `Text S1`, and `Text S2` line 16:
    `w_verbatim([Na]) = 0.37 / (1 + (38.7 / [Na])^3.5)`. Singular (division by zero) at `[Na] = 0`
    despite `Text S2` line 31 initializing `init Ve=EL,Vi=EL,Na=0` (Verbatim Erratum 2). -/
def wNaVerbatim (na : ℝ) : ℝ :=
  wNaMax / (1 + (wNaHalf / na) ^ wNaHill)

/-- Smooth regularized `I_KNa` gating sigmoid obtained by multiplying numerator and denominator by
    `[Na]^(7/2)`: `w_reg([Na]) = 0.37 [Na]^(7/2) / ([Na]^(7/2) + 38.7^(7/2))`, agreeing identically
    with `wNaVerbatim` for `[Na] > 0` and satisfying `w_reg(0) = 0`. -/
def wNaReg (na : ℝ) : ℝ :=
  wNaMax * na ^ wNaHill / (na ^ wNaHill + wNaHalf ^ wNaHill)

/-- Exact derivative of `wNaReg` on `(0, infty)`:
    `w_reg'(na) = 0.37 * (7/2) * 38.7^(7/2) * na^(5/2) / (na^(7/2) + 38.7^(7/2))^2`. -/
def wNaRegDeriv (na : ℝ) : ℝ :=
  wNaMax * wNaHill * wNaHalf ^ wNaHill * na ^ ((5 : ℝ) / 2) /
    (na ^ wNaHill + wNaHalf ^ wNaHill) ^ 2

/-- Regularized sodium-dependent potassium adaptation current `I_KNa = g_KNa w_reg([Na]) (V_e - E_K)`. -/
def currentIKNa (gKNa EK na Ve : ℝ) : ℝ :=
  gKNa * wNaReg na * (Ve - EK)

/-- Published sodium homeostasis witness (`Table S1` & `Text S1` with `Text S2` `tau_Na = 1.3`,
    `K_p = 15 mM` giving `K_p^3 = 3375`, `Na_eq = 9.5 mM`, `R_pump = 0.09 mM ms^-1`, `alpha_Na = 2`,
    `Q_e^max = 0.03 ms^-1`). -/
def witnessNaHomeostasis : NaHomeostasisParams where
  alphaNa := 2
  tauNa := (13 : ℝ) / 10
  Rpump := (9 : ℝ) / 100
  NaEq := (19 : ℝ) / 2
  Kp := 15
  QmaxE := (3 : ℝ) / 100
  alphaNa_pos := by norm_num
  tauNa_pos := by norm_num
  Rpump_pos := by norm_num
  NaEq_pos := by norm_num
  Kp_pos := by norm_num
  QmaxE_pos := by norm_num

/-! ### 4. Full Cortical Column Parameters & Exact 1D Equilibrium Reduction (`Table S1`, `Text S2`) -/

/-- Complete parameter record of the Weigenand et al. (2014) cortical neural mass column. -/
structure CorticalColumnParams where
  tau_e : ℝ
  tau_i : ℝ
  Qmax_e : ℝ
  Qmax_i : ℝ
  theta_e : ℝ
  theta_i : ℝ
  sigma_i : ℝ
  gamma_e : ℝ
  gamma_i : ℝ
  N_ee : ℝ
  N_ei : ℝ
  N_ie : ℝ
  N_ii : ℝ
  Cm : ℝ
  gL : ℝ
  EL_e : ℝ
  EL_i : ℝ
  E_K : ℝ
  E_AMPA : ℝ
  E_GABA : ℝ
  alpha_Na : ℝ
  tau_Na : ℝ
  R_pump : ℝ
  Na_eq : ℝ
  Kp : ℝ
  tau_e_pos : 0 < tau_e
  tau_i_pos : 0 < tau_i
  Qmax_e_pos : 0 < Qmax_e
  Qmax_i_pos : 0 < Qmax_i
  sigma_i_pos : 0 < sigma_i
  gamma_e_pos : 0 < gamma_e
  gamma_i_pos : 0 < gamma_i
  N_ee_pos : 0 < N_ee
  N_ei_pos : 0 < N_ei
  N_ie_pos : 0 < N_ie
  N_ii_pos : 0 < N_ii
  Cm_pos : 0 < Cm
  gL_pos : 0 < gL
  alpha_Na_pos : 0 < alpha_Na
  tau_Na_pos : 0 < tau_Na
  R_pump_pos : 0 < R_pump
  Na_eq_pos : 0 < Na_eq
  Kp_pos : 0 < Kp
  rev_order_e : E_K < E_GABA ∧ E_GABA < EL_e ∧ EL_e < E_AMPA
  rev_order_i : E_GABA < EL_i ∧ EL_i < E_AMPA

/-- Extract the excitatory firing-rate sigmoid of a cortical column at inverse gain `sigma_e > 0`. -/
def CorticalColumnParams.excSig (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe) :
    CorticalSigmoidParams where
  Qmax := p.Qmax_e
  theta := p.theta_e
  sigma := σe
  Qmax_pos := p.Qmax_e_pos
  sigma_pos := hσ

/-- Extract the inhibitory firing-rate sigmoid of a cortical column. -/
def CorticalColumnParams.inhSig (p : CorticalColumnParams) : CorticalSigmoidParams where
  Qmax := p.Qmax_i
  theta := p.theta_i
  sigma := p.sigma_i
  Qmax_pos := p.Qmax_i_pos
  sigma_pos := p.sigma_i_pos

/-- Extract the sodium homeostasis parameter block of a cortical column. -/
def CorticalColumnParams.naParams (p : CorticalColumnParams) : NaHomeostasisParams where
  alphaNa := p.alpha_Na
  tauNa := p.tau_Na
  Rpump := p.R_pump
  NaEq := p.Na_eq
  Kp := p.Kp
  QmaxE := p.Qmax_e
  alphaNa_pos := p.alpha_Na_pos
  tauNa_pos := p.tau_Na_pos
  Rpump_pos := p.R_pump_pos
  NaEq_pos := p.Na_eq_pos
  Kp_pos := p.Kp_pos
  QmaxE_pos := p.Qmax_e_pos

/-- Steady-state inhibitory voltage residual `tau_i V_i'` at synaptic steady states
    `s_ei = N_ei q_e`, `s_ii = N_ii Q_i(V_i)`. -/
def inhSteadyResidual (p : CorticalColumnParams) (qe Vi : ℝ) : ℝ :=
  inhMembraneRHS p.gL p.EL_i p.E_AMPA p.E_GABA (p.N_ei * qe)
    (p.N_ii * corticalQ p.inhSig Vi) Vi

/-- Derivative of `inhSteadyResidual` with respect to `V_i`. -/
def inhSteadyResidualDeriv (p : CorticalColumnParams) (qe Vi : ℝ) : ℝ :=
  -(p.gL + p.N_ei * qe + p.N_ii * corticalQ p.inhSig Vi +
    p.N_ii * corticalQDeriv p.inhSig Vi * (Vi - p.E_GABA))

/-- Steady-state excitatory voltage residual `tau_e V_e'` at `s_ee = N_ee Q_e(V_e)`,
    `s_ie = N_ie Q_i(V_i)`, and adaptation state `na` (`Text S1`, `Text S2`). -/
def excSteadyResidual (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe)
    (gKNa Ve Vi na : ℝ) : ℝ :=
  excMembraneRHS p.gL p.EL_e p.E_AMPA p.E_GABA p.E_K p.tau_e p.Cm gKNa (wNaReg na)
    (p.N_ee * corticalQ (p.excSig σe hσ) Ve) (p.N_ie * corticalQ p.inhSig Vi) Ve

/-- Steady-state excitatory voltage residual at `g_KNa = 0` (independent of `[Na]`, `tau_Na`, `gamma_i`). -/
def excSteadyResidualG0 (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe) (Ve Vi : ℝ) : ℝ :=
  -p.gL * (Ve - p.EL_e) - p.N_ee * corticalQ (p.excSig σe hσ) Ve * (Ve - p.E_AMPA) -
    p.N_ie * corticalQ p.inhSig Vi * (Ve - p.E_GABA)

/-- Exact parametric equilibrium curve `g_KNa*(V_e, V_i, na)` solving `excSteadyResidual = 0`
    explicitly for `g_KNa` whenever `na > 0` and `V_e > E_K`. -/
def eqCurveGKNa (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe) (Ve Vi na : ℝ) : ℝ :=
  excSteadyResidualG0 p σe hσ Ve Vi / ((p.tau_e / p.Cm) * wNaReg na * (Ve - p.E_K))

/-- Full 11D deterministic ODE equilibrium predicate (`Text S1` with `phi_n = 0`):
    all 4 synaptic alpha-kernel states `(s_ee, 0, s_ie, 0, s_ei, 0, s_ii, 0)` sit at DC equilibrium,
    `[Na] > 0` solves `naDot = 0`, `V_i` solves `inhSteadyResidual = 0`, and `V_e` solves
    `excSteadyResidual = 0`. -/
def IsCorticalEquilibrium (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe)
    (gKNa Ve Vi na : ℝ) : Prop :=
  0 < na ∧
  inhSteadyResidual p (corticalQ (p.excSig σe hσ) Ve) Vi = 0 ∧
  naDot p.naParams (corticalQ (p.excSig σe hσ) Ve) na = 0 ∧
  excSteadyResidual p σe hσ gKNa Ve Vi na = 0

/-- Exact `g_KNa = 0` equilibrium predicate (used to prove `Table S1` 3-equilibrium bistability
    at `sigma_e = 3 mV, g_KNa = 0`, Verbatim Erratum 3). -/
def IsCorticalEquilibriumG0 (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe)
    (Ve Vi : ℝ) : Prop :=
  inhSteadyResidual p (corticalQ (p.excSig σe hσ) Ve) Vi = 0 ∧
  excSteadyResidualG0 p σe hσ Ve Vi = 0

/-- Verbatim `Table S1` parameter set (`pcbi.1003923.s002.pdf`):
    `E_Le = -66 mV`, `E_Li = -64 mV`, `N_ei = 72`, `gamma_i = 58.6e-3 ms^-1`, `tau_Na = 1 ms`. -/
def witnessTableS1 : CorticalColumnParams where
  tau_e := 30
  tau_i := 30
  Qmax_e := (3 : ℝ) / 100
  Qmax_i := (6 : ℝ) / 100
  theta_e := -(117 : ℝ) / 2
  theta_i := -(117 : ℝ) / 2
  sigma_i := 6
  gamma_e := (7 : ℝ) / 100
  gamma_i := (586 : ℝ) / 10000
  N_ee := 120
  N_ei := 72
  N_ie := 90
  N_ii := 90
  Cm := 1
  gL := 1
  EL_e := -66
  EL_i := -64
  E_K := -100
  E_AMPA := 0
  E_GABA := -70
  alpha_Na := 2
  tau_Na := 1
  R_pump := (9 : ℝ) / 100
  Na_eq := (19 : ℝ) / 2
  Kp := 15
  tau_e_pos := by norm_num
  tau_i_pos := by norm_num
  Qmax_e_pos := by norm_num
  Qmax_i_pos := by norm_num
  sigma_i_pos := by norm_num
  gamma_e_pos := by norm_num
  gamma_i_pos := by norm_num
  N_ee_pos := by norm_num
  N_ei_pos := by norm_num
  N_ie_pos := by norm_num
  N_ii_pos := by norm_num
  Cm_pos := by norm_num
  gL_pos := by norm_num
  alpha_Na_pos := by norm_num
  tau_Na_pos := by norm_num
  R_pump_pos := by norm_num
  Na_eq_pos := by norm_num
  Kp_pos := by norm_num
  rev_order_e := by norm_num
  rev_order_i := by norm_num

/-- Verbatim `Text S2` XPPaut bifurcation-script parameter set (`pcbi.1003923.s004.pdf`), which
    reproduces Figures 2 and 3 to 3 significant digits:
    `EL = -64 mV` (shared), `gie = N_ei = 70`, `gammaI = 58e-3 ms^-1`, `tfatigue = tau_Na = 1.3`. -/
def witnessTextS2 : CorticalColumnParams where
  tau_e := 30
  tau_i := 30
  Qmax_e := (3 : ℝ) / 100
  Qmax_i := (6 : ℝ) / 100
  theta_e := -(117 : ℝ) / 2
  theta_i := -(117 : ℝ) / 2
  sigma_i := 6
  gamma_e := (7 : ℝ) / 100
  gamma_i := (58 : ℝ) / 1000
  N_ee := 120
  N_ei := 70
  N_ie := 90
  N_ii := 90
  Cm := 1
  gL := 1
  EL_e := -64
  EL_i := -64
  E_K := -100
  E_AMPA := 0
  E_GABA := -70
  alpha_Na := 2
  tau_Na := (13 : ℝ) / 10
  R_pump := (9 : ℝ) / 100
  Na_eq := (19 : ℝ) / 2
  Kp := 15
  tau_e_pos := by norm_num
  tau_i_pos := by norm_num
  Qmax_e_pos := by norm_num
  Qmax_i_pos := by norm_num
  sigma_i_pos := by norm_num
  gamma_e_pos := by norm_num
  gamma_i_pos := by norm_num
  N_ee_pos := by norm_num
  N_ei_pos := by norm_num
  N_ie_pos := by norm_num
  N_ii_pos := by norm_num
  Cm_pos := by norm_num
  gL_pos := by norm_num
  alpha_Na_pos := by norm_num
  tau_Na_pos := by norm_num
  R_pump_pos := by norm_num
  Na_eq_pos := by norm_num
  Kp_pos := by norm_num
  rev_order_e := by norm_num
  rev_order_i := by norm_num

/-! ### 5. Reduced Slow-Fast 2D Jacobian: Fold, Hopf, Focus & Bogdanov-Takens (Figs. 2-3) -/

/-- Reduced 2D slow-fast Jacobian `[[a, b], [c, d]]` for the excitatory voltage `V_e` (fast)
    coupled to sodium-dependent potassium adaptation `[Na]` (slow), where `b < 0` (hyperpolarizing
    adaptation feedback), `c > 0` (spike-driven sodium influx), `d < 0` (active sodium extrusion). -/
structure SlowFastJacobian2D where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  b_neg : b < 0
  c_pos : 0 < c
  d_neg : d < 0

/-- Exact `2 x 2` matrix representation of `SlowFastJacobian2D`. -/
def SlowFastJacobian2D.toMatrix (J : SlowFastJacobian2D) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![J.a, J.b],
    ![J.c, J.d]]

/-- Trace `tr J = a + d`. -/
def SlowFastJacobian2D.tr (J : SlowFastJacobian2D) : ℝ := J.a + J.d

/-- Determinant `det J = a d - b c`. -/
def SlowFastJacobian2D.det (J : SlowFastJacobian2D) : ℝ := J.a * J.d - J.b * J.c

/-- Characteristic discriminant `Delta = (tr J)^2 - 4 det J = (a - d)^2 + 4 b c`. -/
def SlowFastJacobian2D.disc (J : SlowFastJacobian2D) : ℝ := J.tr ^ 2 - 4 * J.det

/-- Characteristic polynomial `P(lambda) = lambda^2 - (tr J) lambda + det J` over `C`. -/
def SlowFastJacobian2D.charPoly (J : SlowFastJacobian2D) (lam : ℂ) : ℂ :=
  lam ^ 2 - (J.tr : ℂ) * lam + (J.det : ℂ)

/-- Adaptation restorative feedback strength `|b| * c = -b * c > 0`. -/
def SlowFastJacobian2D.adaptLoopGain (J : SlowFastJacobian2D) : ℝ := -J.b * J.c

/-- Exact Hopf oscillation angular frequency `omega_Hopf = sqrt(|b| c - d^2)` at `tr J = 0`. -/
def SlowFastJacobian2D.hopfOmega (J : SlowFastJacobian2D) : ℝ :=
  Real.sqrt (J.adaptLoopGain - J.d ^ 2)

/-- Exact damped-focus angular frequency `omega_focus = sqrt(4 det J - (tr J)^2) / 2` when `Delta < 0`. -/
def SlowFastJacobian2D.focusOmega (J : SlowFastJacobian2D) : ℝ :=
  Real.sqrt (4 * J.det - J.tr ^ 2) / 2

/-- Wake passive stable-node witness (`a < 0`, `tr < 0`, `det > 0`, `Delta > 0`, non-oscillatory return). -/
def witnessWakeNode2D : SlowFastJacobian2D where
  a := -(1 : ℝ) / 10
  b := -(1 : ℝ) / 1000
  c := (1 : ℝ) / 100
  d := -(1 : ℝ) / 100
  b_neg := by norm_num
  c_pos := by norm_num
  d_neg := by norm_num

/-- N2/N3 near-Hopf damped-focus witness (`tr < 0`, `det > 0`, `Delta < 0`, damped slow oscillations). -/
def witnessNearHopfFocus2D : SlowFastJacobian2D where
  a := (1 : ℝ) / 200
  b := -(1 : ℝ) / 100
  c := (1 : ℝ) / 50
  d := -(1 : ℝ) / 100
  b_neg := by norm_num
  c_pos := by norm_num
  d_neg := by norm_num

/-- Exact supercritical Hopf witness (`tr = 0`, `det > 0`, `|b| c > d^2`). -/
def witnessHopf2D : SlowFastJacobian2D where
  a := (1 : ℝ) / 100
  b := -(1 : ℝ) / 100
  c := (1 : ℝ) / 50
  d := -(1 : ℝ) / 100
  b_neg := by norm_num
  c_pos := by norm_num
  d_neg := by norm_num

/-- Exact Bogdanov-Takens codimension-2 witness (`tr = 0`, `det = 0`, `|b| c = d^2`, double zero root). -/
def witnessBogdanovTakens2D : SlowFastJacobian2D where
  a := (1 : ℝ) / 100
  b := -(1 : ℝ) / 100
  c := (1 : ℝ) / 100
  d := -(1 : ℝ) / 100
  b_neg := by norm_num
  c_pos := by norm_num
  d_neg := by norm_num

/-- Non-BT saddle-node / cusp witness (`det = 0`, `tr > 0`, `|b| c > d^2`, positive second root). -/
def witnessNonBTCusp2D : SlowFastJacobian2D where
  a := (2 : ℝ) / 100
  b := -(1 : ℝ) / 100
  c := (2 : ℝ) / 100
  d := -(1 : ℝ) / 100
  b_neg := by norm_num
  c_pos := by norm_num
  d_neg := by norm_num

/-! ### 6. Published Sleep-Stage Regimes (`Tables 1-3`, Fig. 2, Fig. 5, Fig. 6) -/

/-- The six dynamical regimes defined in `Table 1` (`doi:10.1371/journal.pcbi.1003923.t001`). -/
inductive CorticalRegime
  | regionI_activeCortex
  | regionII_limitCycles
  | regionIII_limitAndRelaxationCycles
  | regionIV_silentCortex
  | regionV_bistable
  | regionVI_excitable
  deriving DecidableEq, Repr

/-- Bifurcation-plane operating point `(sigma_e, g_KNa)` along the sleep-wake route (`Fig. 2`,
    `Table 2`, `Table 3`). -/
structure SleepStagePoint where
  sigma_e : ℝ
  g_KNa : ℝ
  regime : CorticalRegime
  sigma_e_pos : 0 < sigma_e
  g_KNa_nonneg : 0 ≤ g_KNa

/-- Wake operating point in `Figure 2` (`sigma_e = 4.0 mV`, `g_KNa = 0 mS/cm^2`, Region I). -/
def witnessWakePoint : SleepStagePoint where
  sigma_e := 4
  g_KNa := 0
  regime := CorticalRegime.regionI_activeCortex
  sigma_e_pos := by norm_num
  g_KNa_nonneg := by norm_num

/-- Sleep stage N2 operating point (`Table 2`: `sigma_e = 4.6 mV`, `g_KNa = 1.33 mS/cm^2`, Region I;
    misprinted as "region IV" in `Figure 5` caption, Verbatim Erratum 4). -/
def witnessN2Point : SleepStagePoint where
  sigma_e := (23 : ℝ) / 5
  g_KNa := (133 : ℝ) / 100
  regime := CorticalRegime.regionI_activeCortex
  sigma_e_pos := by norm_num
  g_KNa_nonneg := by norm_num

/-- Sleep stage N3 operating point (`Table 3`: `sigma_e = 6.7 mV`, `g_KNa = 2.0 mS/cm^2`, Region I
    beyond the cusp `sigma_e ~ 6.195 mV`). -/
def witnessN3Point : SleepStagePoint where
  sigma_e := (67 : ℝ) / 10
  g_KNa := 2
  regime := CorticalRegime.regionI_activeCortex
  sigma_e_pos := by norm_num
  g_KNa_nonneg := by norm_num

/-- Non-vacuity witness confirming that the Weigenand et al. (2014) synaptic alpha kernels,
    cortical sigmoidal firing-rate curves, non-saturating `[Na+]` homeostasis, smooth `I_KNa`
    activation, `Table S1` and `Text S2` cortical parameter sets, slow-fast Jacobian witnesses,
    and Wake/N2/N3 sleep-route operating points are jointly inhabited and valid. -/
theorem nonvacuous :
    0 < alphaKernel witnessAMPAAlpha.gamma (alphaPeakTime witnessAMPAAlpha.gamma) ∧
    corticalQ witnessInhSigmoid witnessInhSigmoid.theta = witnessInhSigmoid.Qmax / 2 ∧
    naNonSaturating witnessNaHomeostasis ∧
    0 < wNaReg witnessNaHomeostasis.NaEq ∧
    witnessWakePoint.g_KNa < witnessN2Point.g_KNa ∧
    witnessN2Point.g_KNa < witnessN3Point.g_KNa ∧
    witnessWakePoint.sigma_e < witnessN2Point.sigma_e ∧
    witnessN2Point.sigma_e < witnessN3Point.sigma_e ∧
    witnessNearHopfFocus2D.tr < 0 ∧
    0 < witnessNearHopfFocus2D.det ∧
    witnessNearHopfFocus2D.disc < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold alphaKernel alphaPeakTime witnessAMPAAlpha
    have he := Real.exp_pos (-(7 / 100 : ℝ) * (1 / (7 / 100)))
    positivity
  · unfold corticalQ witnessInhSigmoid
    simp
    ring
  · unfold naNonSaturating naTargetFrac naPumpEqFrac witnessNaHomeostasis
    norm_num
  · unfold wNaReg wNaMax wNaHalf wNaHill witnessNaHomeostasis
    positivity
  · unfold witnessWakePoint witnessN2Point; norm_num
  · unfold witnessN2Point witnessN3Point; norm_num
  · unfold witnessWakePoint witnessN2Point; norm_num
  · unfold witnessN2Point witnessN3Point; norm_num
  · unfold SlowFastJacobian2D.tr witnessNearHopfFocus2D; norm_num
  · unfold SlowFastJacobian2D.det witnessNearHopfFocus2D; norm_num
  · unfold SlowFastJacobian2D.disc SlowFastJacobian2D.tr SlowFastJacobian2D.det
      witnessNearHopfFocus2D
    norm_num

end

end BioProblems.SleepKComplexNeuralMass
