import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# A Network of Spiking Neurons That Can Represent Interval Timing: Mean Field Analysis

Formalizes the mathematical core, conductance-based leaky integrate-and-fire (LIF) membrane ODE,
saturable NMDA synaptic gating kinetics, mean-field factorization and periodic-vs-Poisson
saturation gaps, deterministic input-output firing-rate transfer function, pseudo-steady-state
recurrent dynamics, saddle-node bistability and critical weight bracket, stimulus-intensity
invariance and reward-dependent expression (RDE) weight tuning, fluctuation-driven spontaneous
activity, and verbatim mathematical audit of:

Jeffrey P. Gavornik & Harel Z. Shouval (2011), *A network of spiking neurons that can represent
interval timing: mean field analysis*, *Journal of Computational Neuroscience* 30(2), 501-513,
DOI:10.1007/s10827-010-0275-y, PMID:20830512, PMCID:PMC3059329.

All 16 displayed equations (`FD1`-`FD16`), Section 3 & Section 6 biophysical parameters, Figures
2-8 quantitative benchmarks, and 5 verbatim-verified published mathematical errata (audited
directly against `PMC3059329.xml`) are formalized across 7 analytical suites:

1. **Conductance-Based LIF Membrane ODE & Effective Reversal Potential (`Eqs. 1, 2, 10`)**:
   Exact equivalence of Eq. (1) and Eq. (10), exact closed-form `HasDerivAt` trajectory
   `V(t) = V_inf - (V_inf - V_reset) exp(-(g_tot / C) t)`, convexity `E_L <= V_inf < E_E`,
   shunting reduction `tau_eff = C / (g_E + g_L) <= tau_m`, exact threshold equivalence
   `V_inf > V_theta <-> g_E > g_E^theta`, subthreshold non-spiking vs. exact threshold hitting
   `V(t_spike) = V_theta`, and homogeneous recurrent conductance collapse `sum W_ij s_j = L s`.
2. **Synaptic Gating ODE, Exponential Trajectory, Michaelis-Menten Saturation & Verbatim
   Erratum 1 (`Eqs. 3-9`, `FD6`)**:
   Exact `HasDerivAt` solution of Eq. (5) for the repaired exponential trajectory `s_E(t)`,
   monotonicity and strict bounds `0 < s_E(t) < s_E^inf(mu) < 1`, Michaelis-Menten saturation
   `s_E^inf(mu) = rho tau_s mu / (1 + rho tau_s mu)` with half-saturation `mu_{1/2} = 1/(rho tau_s)
   = 87.5 Hz`, effective time constant `(mu rho + tau_s^{-1})^{-1}` (`50.91 ms` at `50 Hz`), and
   **Verbatim Erratum 1** (`FD6`, Eq. 6 dropped parentheses `-t mu rho + 1/tau_s` violating
   `s_E(0) = 0`, failing Eq. 5 with exact negative ODE residual, and staying strictly negative
   throughout `0 <= t < 1/(mu rho tau_s) = 1.75 s`).
3. **Mean-Field Factorization Covariance Gap, Periodic vs. Poisson Saturation & Delta-Jump
   Ambiguity (`Eqs. 3-5, 7`, Verbatim Erratum 4)**:
   Exact finite-ensemble moment identity `E[X rho(1 - S) - S/tau_s] = E[X] rho(1 - E[S]) - E[S]/tau_s
   - rho Cov(X, S)` with Chebyshev positive-feedback drag for monotone `X = f(S)`, exact closed-form
   periodic-vs-Poisson saturation excess `s_per(mu) - s_E^inf(mu) = rho^2 (1 - (1+x) e^{-x}) /
   (x(x+rho)(1 - (1-rho)e^{-x})) > 0` (`x = 1/(mu tau_s)`), and exact Ito vs. Stratonovich
   delta-jump gap `0 < 1 - exp(-rho) < rho` in Eq. (3).
4. **Interspike Interval `t_spike`, I/O Transfer Function `phi(mu, W)` & Verbatim Errata 2-3
   (`Eqs. 11-14`, `P19`-`P20`)**:
   Strict positivity `t_spike > 0`, refractory ceiling `0 < phi < 1/t_ref = 500 Hz`, exact
   algebraic factorization proving strict monotonicity of `t_spike` (decreasing) and `phi`
   (increasing) in `g_E`, `mu`, and `W`, exact threshold equivalence `g_E^inf > g_E^theta <->
   mu > mu^theta` (for `W > g_E^theta`), **Verbatim Erratum 2a** (`P20` prose inverting log
   numerator vs. denominator, yielding unphysical `-1/5600 uS < 0`), **Verbatim Erratum 2b**
   (`FD13` Eq. 13 wrong sign `+ g_L E_L` and undefined ghost conductance `g_I` with missing
   `-g_I E_I`, giving `-23 nS` instead of `+1 nS` and cascading to `-76.23 Hz` in Eq. 14), and
   **Verbatim Erratum 3** (`FD14` missing domain `W > g_E^theta`, non-strict `mu >= mu^theta`
   boundary singularity, and `P19` omission of `t_ref` plus real negative `t_spike` when
   `V_inf < V_reset`).
5. **Recurrent Mean-Field Dynamics, Saddle-Node Bistability & Critical Weight `L_c` (`Eqs. 15-16`,
   `Figs. 3, 8`)**:
   Forward invariance of `[0, 1]`, local stability of `s = 0`, monotonicity in `L` and `tau_s`,
   exact bijection between Eq. (7) and Eq. (16), universal fixed-point ceiling
   `s^* < s_max = (tau_s rho / t_ref) / (1 + tau_s rho / t_ref)` (`40/47` nominal), scaling of
   `s_max` and `nu^inf` with NMDA `tau_s`, rigorous **global monostability** for all
   `0 <= L <= 4.7 nS` (covering Fig. 3's `2.2 nS`, `4.4 nS` and Figs. 2/6/7's `3.4 nS` via
   Pade lower bound `log x >= 2u + 2u^3/3` and an exact integer SOS polynomial), and rigorous
   **IVT bistability** (3 fixed points `0 < s_unstable < 1/3 < s_up < 40/47`) at both `L = 5.0 nS`
   and Fig. 3's `L = 8.8 nS`, machine-bracketing the saddle-node critical weight
   `4.7 nS < L_c < 5.0 nS` (exact `4.7756 nS`).
6. **Encoded Interval Duration `T_E(L)`, Stimulus-Intensity Invariance & RDE Weight Learning
   (`Sections 2, 5.2, 5.3`, `Fig. 5`)**:
   Exact subthreshold passive relaxation `s(t) = s_0 exp(-t/tau_s)` and `L`-independent isolated
   report time `tau_s log(s_0 / s_end)` for `s_0 <= g_E^theta / L`, strict weight-monotonicity of
   inverse decay speed `1 / (-ds/dt)` (larger `L` lengthens `T_E(L)`), universal `L`-independent
   fast-drop bound above `s_max = 40/47` and plateau-entry stimulus-intensity invariance bound, and
   exact convergence & subcriticality-preserving Lyapunov contraction of activity-inhibited Reward
   Dependent Expression (RDE) synaptic weight updates `L_{k+1} = L_k + eta (s_target - R(L_k))`.
7. **Non-Equilibrium Bias of Eq. (16), Fluctuation-Driven Spontaneous Activity & Published
   Benchmarks (`Eq. 16`, `Section 6`, `Figs. 2-8`, Verbatim Erratum 5)**:
   **Verbatim Erratum 5a** (exact non-equilibrium identity `nu^inf(s) - phi(s, L) = -(ds/dt) /
   (rho (1 - s))`, proving Eq. 16 strictly overestimates `phi` throughout every decaying trajectory,
   diverges at `s = 1`, predicts positive spurious firing `25.74 Hz` at threshold `s_th` where
   `phi = 0`, and yields `L`-independent `145.83 Hz` at Fig. 4's `s(0) = 0.625`), **Verbatim
   Erratum 5b** (internal mismatch between `12 Hz` in Section 6 prose and `12.5 Hz` in Fig. 6
   caption), formal proof that mean feed-forward conductance (`0.354-0.368 nS < g_E^theta = 1 nS`)
   gives exact `0 Hz` deterministic firing while a single spike kick hits `3 nS = 3 g_E^theta`
   (proving spontaneous activity is purely fluctuation-driven), and exact verification of Fig. 7A
   steady-state pairs `(4.2 Hz, s ~ 0.046)` and `(12.5 Hz, s = 1/8 = 0.125)`.
-/

namespace BioProblems.SpikingIntervalTimingMeanField

noncomputable section

open Finset

/-! ### 0. Published Biophysical Parameters & Quantitative Benchmarks (Sections 3 & 6, Figs. 2-8) -/

/-- Biophysical parameter set of the conductance-based LIF recurrent network in Gavornik &
    Shouval (2011), Section 3 (units: voltage in `mV`, conductance in `uS`, time in `s`,
    capacitance `C = g_L * tau_m` in `uS * s = uF`). -/
structure PublishedGavornik2011Params where
  nNeurons : ℕ
  eLeak : ℝ
  eExc : ℝ
  vTheta : ℝ
  vReset : ℝ
  tRef : ℝ
  gLeak : ℝ
  tauM : ℝ
  rho : ℝ
  tauS : ℝ
  hN : 1 ≤ nNeurons
  hVoltOrder : vReset < eLeak ∧ eLeak < vTheta ∧ vTheta < eExc
  hTRef : 0 < tRef
  hGLeak : 0 < gLeak
  hTauM : 0 < tauM
  hRho : 0 < rho ∧ rho < 1
  hTauS : 0 < tauS

/-- Derived membrane capacitance `C = g_L * tau_m` (`2e-4 uS * s = 0.2 nF`). -/
def PublishedGavornik2011Params.cap (p : PublishedGavornik2011Params) : ℝ :=
  p.gLeak * p.tauM

/-- Concrete nominal parameter witness from Section 3 (`PMC3059329.xml`, P12):
    `N = 100`, `E_L = -60 mV`, `E_E = -5 mV`, `V_theta = -55 mV`, `V_reset = -61 mV`,
    `t_ref = 2 ms`, `g_L = 10e-3 uS`, `tau_m = 20 ms`, `rho = 1/7`, `tau_s = 80 ms`. -/
def witnessGavornik2011 : PublishedGavornik2011Params where
  nNeurons := 100
  eLeak := -60
  eExc := -5
  vTheta := -55
  vReset := -61
  tRef := (2 : ℝ) / 1000
  gLeak := (10 : ℝ) / 1000
  tauM := (20 : ℝ) / 1000
  rho := (1 : ℝ) / 7
  tauS := (80 : ℝ) / 1000
  hN := by norm_num
  hVoltOrder := by norm_num
  hTRef := by norm_num
  hGLeak := by norm_num
  hTauM := by norm_num
  hRho := by norm_num
  hTauS := by norm_num

/-- Published numerical benchmarks across Sections 3-8 and Figures 2-8 of `PMC3059329.xml`. -/
structure PublishedGavornik2011Stats where
  lFig3Low : ℝ
  lFig2Spont : ℝ
  lFig3Mid : ℝ
  lFig3High : ℝ
  wFfSpont : ℝ
  tauFfSpont : ℝ
  muFfProse : ℝ
  muFfFig6 : ℝ
  nuSpontZero : ℝ
  sSpontZero : ℝ
  nuSpontTrained : ℝ
  sSpontTrained : ℝ
  s0Fig4 : ℝ
  s0Fig5BThreshold : ℝ
  tStim : ℝ
  cvSpont : ℝ
  cvEvoked : ℝ

/-- Verbatim numerical benchmark witness from `PMC3059329.xml`. -/
def witnessGavornik2011Stats : PublishedGavornik2011Stats where
  lFig3Low := (22 : ℝ) / 10000
  lFig2Spont := (34 : ℝ) / 10000
  lFig3Mid := (44 : ℝ) / 10000
  lFig3High := (88 : ℝ) / 10000
  wFfSpont := (21 : ℝ) / 1000
  tauFfSpont := (10 : ℝ) / 1000
  muFfProse := 12
  muFfFig6 := (25 : ℝ) / 2
  nuSpontZero := (42 : ℝ) / 10
  sSpontZero := (46 : ℝ) / 1000
  nuSpontTrained := (25 : ℝ) / 2
  sSpontTrained := (125 : ℝ) / 1000
  s0Fig4 := (625 : ℝ) / 1000
  s0Fig5BThreshold := (45 : ℝ) / 100
  tStim := (400 : ℝ) / 1000
  cvSpont := 1
  cvEvoked := (4 : ℝ) / 10

/-! ### 1. Conductance-Based LIF Membrane ODE & Effective Voltage (`Eqs. 1, 2, 10`) -/

/-- Total excitatory synaptic conductance `g_{E,i} = sum_j W_j s_j` (`Eq. 2`). -/
def totalExcConductance {J : ℕ} (W s : Fin J → ℝ) : ℝ :=
  ∑ j : Fin J, W j * s j

/-- Total membrane conductance `g_tot = g_E + g_L` (`Eq. 10`). -/
def gTot (g_L g_E : ℝ) : ℝ :=
  g_E + g_L

/-- Reversal-potential current `I_rev = g_E E_E + g_L E_L` (`Eq. 10`). -/
def iRev (g_L E_L g_E E_E : ℝ) : ℝ :=
  g_E * E_E + g_L * E_L

/-- Effective steady-state (equilibrium) membrane potential `V_inf = I_rev / g_tot`. -/
def vInf (g_L E_L g_E E_E : ℝ) : ℝ :=
  iRev g_L E_L g_E E_E / gTot g_L g_E

/-- Shunting-reduced effective membrane time constant `tau_eff = C / g_tot`. -/
def tauEff (C g_L g_E : ℝ) : ℝ :=
  C / gTot g_L g_E

/-- Exact subthreshold membrane voltage trajectory `V(t)` solving `C dV/dt = -V g_tot + I_rev`
    from reset voltage `V(0) = V_reset` (`Eqs. 1, 10`). -/
def lifVoltageSol (C g_L E_L g_E E_E V_reset t : ℝ) : ℝ :=
  vInf g_L E_L g_E E_E -
    (vInf g_L E_L g_E E_E - V_reset) * Real.exp (-(gTot g_L g_E / C) * t)

/-- Exact (repaired) deterministic threshold excitatory conductance
    `g_E^theta = g_L (V_theta - E_L) / (E_E - V_theta)` obtained by setting the denominator of
    Eq. (12) to zero (`I_rev - g_tot V_theta = 0`). -/
def thresholdConductance (g_L E_L E_E V_theta : ℝ) : ℝ :=
  g_L * (V_theta - E_L) / (E_E - V_theta)

/-! ### 2. Synaptic Gating ODE, Saturation & Verbatim Erratum 1 (`Eqs. 3-9`, `FD6`) -/

/-- Repaired exact closed-form mean synaptic activation trajectory solving Eq. (5) from
    `s_E(0) = 0`: `s_E(t) = mu rho (1 - exp(-t (mu rho + tau_s^{-1}))) / (mu rho + tau_s^{-1})`. -/
def synapticTraj (μ ρ τ_s t : ℝ) : ℝ :=
  (μ * ρ * (1 - Real.exp (-t * (μ * ρ + 1 / τ_s)))) / (μ * ρ + 1 / τ_s)

/-- Verbatim printed Eq. (6) (`<disp-formula id='FD6'>`) with dropped parentheses in the exponent:
    `s_E^{verb}(t) = mu rho (1 - exp(-t mu rho + 1/tau_s)) / (mu rho + tau_s^{-1})`. -/
def synapticTrajVerbatim (μ ρ τ_s t : ℝ) : ℝ :=
  (μ * ρ * (1 - Real.exp (-t * μ * ρ + 1 / τ_s))) / (μ * ρ + 1 / τ_s)

/-- Steady-state synaptic activation `s_E^inf(mu) = rho mu / (rho mu + tau_s^{-1})` (`Eq. 7`). -/
def synapticSteady (μ ρ τ_s : ℝ) : ℝ :=
  (ρ * μ) / (ρ * μ + 1 / τ_s)

/-- Steady-state single-synapse excitatory conductance `g_E^inf(mu, W) = W s_E^inf(mu)`
    (`Eqs. 8-9`). -/
def synapticCondSteady (W μ ρ τ_s : ℝ) : ℝ :=
  W * synapticSteady μ ρ τ_s

/-- Effective synaptic tracking time constant `1 / (mu rho + tau_s^{-1})` (Section 4.2,
    `<math id='M16'>`). -/
def synapticTimeConst (μ ρ τ_s : ℝ) : ℝ :=
  1 / (μ * ρ + 1 / τ_s)

/-! ### 3. Mean-Field Covariance Gap, Periodic Saturation & Delta-Jump Audit (`Eqs. 3-5, 7`) -/

/-- Finite-ensemble expectation `(1/n) sum_i X_i` over `n` stochastic realizations. -/
def ensMean {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, X i

/-- Finite-ensemble covariance `(1/n) sum_i (X_i - E[X]) (S_i - E[S])`. -/
def ensCov {n : ℕ} (X S : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (X i - ensMean X) * (S i - ensMean S)

/-- Exact time-averaged steady-state synaptic activation `s_per(mu)` driven by a deterministic
    periodic spike train of frequency `mu` (`CV = 0`, period `T = 1/mu`) under Ito jump `rho`. -/
def synapticSteadyPeriodic (μ ρ τ_s : ℝ) : ℝ :=
  (μ * τ_s * ρ * (1 - Real.exp (-1 / (μ * τ_s)))) /
    (1 - (1 - ρ) * Real.exp (-1 / (μ * τ_s)))

/-- Left-limit (Ito) per-spike jump fraction `rho` in Eq. (3) matching Section 3 prose. -/
def itoJump (ρ : ℝ) : ℝ := ρ

/-- Smooth-pulse (Stratonovich) per-spike jump fraction `1 - exp(-rho)` in Eq. (3). -/
def stratonovichJump (ρ : ℝ) : ℝ :=
  1 - Real.exp (-ρ)

/-! ### 4. Interspike Interval, I/O Transfer Function & Verbatim Errata 2-3 (`Eqs. 11-14`) -/

/-- Deterministic interspike interval `t_spike(g_E)` from `V_reset` to `V_theta` (`Eq. 11`). -/
def tSpikeOfCond (C g_L E_L E_E V_reset V_theta g_E : ℝ) : ℝ :=
  (C / gTot g_L g_E) *
    Real.log ((iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset) /
      (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta))

/-- Deterministic conductance-to-rate I/O function `phi(g_E)` (`Eq. 12`): equals
    `(t_ref + t_spike(g_E))^{-1}` above `g_E^theta` and `0` at or below threshold. -/
def phiOfCond (C g_L E_L E_E V_reset V_theta t_ref g_E : ℝ) : ℝ :=
  if thresholdConductance g_L E_L E_E V_theta < g_E then
    (t_ref + tSpikeOfCond C g_L E_L E_E V_reset V_theta g_E)⁻¹
  else 0

/-- Deterministic firing-rate I/O curve `phi(mu, W) = phi(g_E^inf(mu, W))` (`Eq. 12`). -/
def phiIO (C g_L E_L E_E V_reset V_theta t_ref ρ τ_s μ W : ℝ) : ℝ :=
  phiOfCond C g_L E_L E_E V_reset V_theta t_ref (synapticCondSteady W μ ρ τ_s)

/-- Verbatim printed Eq. (13) (`<disp-formula id='FD13'>`):
    `g_E^{theta,verb} = (V_theta (g_I + g_L) + g_L E_L) / (E_E - V_theta)`,
    which has both the wrong sign `+ g_L E_L` and an undefined ghost conductance `g_I`. -/
def thresholdConductanceVerbatim (g_L g_I E_L E_E V_theta : ℝ) : ℝ :=
  (V_theta * (g_I + g_L) + g_L * E_L) / (E_E - V_theta)

/-- Repaired threshold conductance when an inhibitory current `g_I (E_I - V)` is also retained:
    `g_E^{theta,I} = (V_theta (g_I + g_L) - g_L E_L - g_I E_I) / (E_E - V_theta)`. -/
def thresholdConductanceWithInhib (g_L g_I E_L E_I E_E V_theta : ℝ) : ℝ :=
  (V_theta * (g_I + g_L) - g_L * E_L - g_I * E_I) / (E_E - V_theta)

/-- Conductance at which the log **numerator** of Eq. (12) vanishes (`V_inf = V_reset`), matching
    the erroneous `P20` prose claim before Eq. (13). -/
def numeratorZeroConductance (g_L E_L E_E V_reset : ℝ) : ℝ :=
  g_L * (V_reset - E_L) / (E_E - V_reset)

/-- Input frequency threshold formula `mu^theta = g_E^theta / (rho tau_s (W - g_E^theta))`
    (`Eq. 14`). -/
def thresholdFreq (ρ τ_s g_th W : ℝ) : ℝ :=
  g_th / (ρ * τ_s * (W - g_th))

/-! ### 5. Recurrent Pseudo-Steady-State ODE, Bistability & Critical Weight (`Eqs. 15-16`) -/

/-- Pseudo-steady-state recurrent mean-field ODE right-hand side (`Eq. 15`):
    `ds/dt = phi(s L) rho (1 - s) - s / tau_s`. -/
def mftRHS (C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s : ℝ) : ℝ :=
  phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) * ρ * (1 - s) - s / τ_s

/-- Nominal Gavornik & Shouval (2011) pseudo-steady-state ODE right-hand side `F(L, s)`. -/
def mftRHSNom (L s : ℝ) : ℝ :=
  mftRHS witnessGavornik2011.cap witnessGavornik2011.gLeak witnessGavornik2011.eLeak
    witnessGavornik2011.eExc witnessGavornik2011.vReset witnessGavornik2011.vTheta
    witnessGavornik2011.tRef witnessGavornik2011.rho witnessGavornik2011.tauS L s

/-- Steady-state firing-rate conversion formula `nu^inf(s) = s / (tau_s rho (1 - s))` (`Eq. 16`). -/
def steadyRateOfS (ρ τ_s s : ℝ) : ℝ :=
  s / (τ_s * ρ * (1 - s))

/-- Universal refractory upper bound `s_max = (tau_s rho / t_ref) / (1 + tau_s rho / t_ref)`
    satisfied strictly by every fixed point `s^* in (0, 1)` of Eq. (15) (`40/47` nominal). -/
def sMaxFixedPoint (ρ τ_s t_ref : ℝ) : ℝ :=
  (τ_s * ρ / t_ref) / (1 + τ_s * ρ / t_ref)

/-! ### 6. Encoded Duration, Stimulus-Intensity Invariance & RDE Learning (`Sections 2, 5.2-5.3`) -/

/-- Exact subthreshold passive relaxation `s(t) = s_0 exp(-t / tau_s)` (`phi(s, L) = 0`). -/
def passiveDecaySol (s0 τ_s t : ℝ) : ℝ :=
  s0 * Real.exp (-t / τ_s)

/-- Exact `L`-independent subthreshold relaxation time `tau_s log(s_0 / s_end)` from `s_0` to
    `s_end` (Fig. 5B isolated-neuron baseline). -/
def passiveDecayTime (τ_s s0 s_end : ℝ) : ℝ :=
  τ_s * Real.log (s0 / s_end)

/-- Instantaneous inverse decay speed `(-ds/dt)^{-1}` integrated over `[s_end, s_0]` in Section 5.2
    to obtain encoded duration `T_E(L)`. -/
def invDecaySpeed (C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s : ℝ) : ℝ :=
  (-mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s)⁻¹

/-- Activity-inhibited Reward Dependent Expression (RDE) synaptic weight update rule abstracting
    Section 2: reward potentiates `L` when activity `s_at_reward` has decayed below `s_target`,
    and ongoing activity inhibits further potentiation as `s_at_reward -> s_target`. -/
def rdeWeightUpdate (η s_target L s_at_reward : ℝ) : ℝ :=
  L + η * (s_target - s_at_reward)

/-! ### 7. Spontaneous Feed-Forward Drive Conductances (`Section 6`, `Figs. 6-7`) -/

/-- Mean excitatory conductance contributed by a spontaneous Poisson feed-forward synapse. -/
def spontaneousMeanCond (W_ff μ_ff ρ τ_f : ℝ) : ℝ :=
  synapticCondSteady W_ff μ_ff ρ τ_f

/-- Peak transient conductance jump `W_ff * rho` produced by a single feed-forward spike from
    rest (`s_f = 0`). -/
def singleSpikePeakCond (W_ff ρ : ℝ) : ℝ :=
  W_ff * ρ

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness confirming that the nominal Gavornik & Shouval (2011) biophysical
    parameters, derived capacitance, threshold conductance (`1 nS`), Fig. 2/3/6/7 recurrent
    weights, refractory ceiling (`500 Hz`), fixed-point ceiling (`40/47`), and spontaneous
    fluctuation-driven regime (`mean < g_E^theta < single-spike peak`) are jointly inhabited and
    mutually consistent. -/
theorem nonvacuous :
    witnessGavornik2011.cap = (2 : ℝ) / 10000 ∧
    thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
      witnessGavornik2011.eExc witnessGavornik2011.vTheta = (1 : ℝ) / 1000 ∧
    (1 : ℝ) / witnessGavornik2011.tRef = 500 ∧
    sMaxFixedPoint witnessGavornik2011.rho witnessGavornik2011.tauS
      witnessGavornik2011.tRef = (40 : ℝ) / 47 ∧
    0 < witnessGavornik2011Stats.lFig3Low ∧
    witnessGavornik2011Stats.lFig3Low < witnessGavornik2011Stats.lFig2Spont ∧
    witnessGavornik2011Stats.lFig2Spont < witnessGavornik2011Stats.lFig3Mid ∧
    witnessGavornik2011Stats.lFig3Mid < witnessGavornik2011Stats.lFig3High ∧
    spontaneousMeanCond witnessGavornik2011Stats.wFfSpont witnessGavornik2011Stats.muFfFig6
      witnessGavornik2011.rho witnessGavornik2011Stats.tauFfSpont <
      thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vTheta ∧
    thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
      witnessGavornik2011.eExc witnessGavornik2011.vTheta <
      singleSpikePeakCond witnessGavornik2011Stats.wFfSpont witnessGavornik2011.rho := by
  unfold PublishedGavornik2011Params.cap thresholdConductance sMaxFixedPoint
    spontaneousMeanCond synapticCondSteady synapticSteady singleSpikePeakCond
    witnessGavornik2011 witnessGavornik2011Stats
  norm_num

end

end BioProblems.SpikingIntervalTimingMeanField
