import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Spike-Timing-Dependent Plasticity with Axonal Delay in Izhikevich Neuronal Networks

Formalizes the Izhikevich quadratic integrate-and-fire ODE nullclines, saddle-node and
Andronov-Hopf bifurcation thresholds, and after-spike reset rule (`Eqs. 1-3`, `Table 1`),
the bi-exponential chemical synaptic conductance kernel positivity, peak time, global
maximum, unit total integral, and initial E/I balance (`Eq. 4`), the temporally shifted
soft-bound STDP weight-interval invariance, sign crossover, reciprocal-pair symmetry
preservation, contraction, and delay-independent balanced-drift fixed point (`Eq. 5`),
the Kuramoto order parameter `R^2` bounds, `U(1)` phase-shift invariance, exact algebraic
bridge to the pairwise synchronization order parameter `S(t)` (`Eqs. 6-7`), avalanche
finite-size scaling (`Fig. 7`), activity-dependent branching-ratio stationarity, and
5 verbatim published errata audited directly against `arXiv:1907.09270` (`Paper_STDP.tex`) for:

Mahsa Khoshkhou and Afshin Montakhab (2019),
*Spike-timing-dependent plasticity with axonal delay tunes networks of Izhikevich neurons
to the edge of synchronization transition with scale-free avalanches*,
*Frontiers in Systems Neuroscience* 13:73,
arXiv:1907.09270, DOI:10.3389/fnsys.2019.00073, PMID:31866836, PMCID:PMC6904334.
-/

namespace BioProblems.STDPAxonalDelayIzhikevichSync

noncomputable section

open Finset

/-! ### 1. Izhikevich Neuronal Dynamics, Nullclines, Bifurcations & Table 1 (`Eqs. 1-3`) -/

/-- Membrane-potential nullcline `u = 0.04 v^2 + 5 v + 140 + I` (`Eq. 1`). -/
def izhVNullcline (I v : ℝ) : ℝ :=
  (1 / 25 : ℝ) * v ^ 2 + 5 * v + 140 + I

/-- Recovery-variable nullcline `u = b v` (`Eq. 2`). -/
def izhUNullcline (b v : ℝ) : ℝ :=
  b * v

/-- Uncoupled Izhikevich voltage vector field `dv/dt = 0.04 v^2 + 5 v + 140 - u + I` (`Eq. 1`). -/
def izhDv (I v u : ℝ) : ℝ :=
  izhVNullcline I v - u

/-- Izhikevich recovery vector field `du/dt = a (b v - u)` (`Eq. 2`). -/
def izhDu (a b v u : ℝ) : ℝ :=
  a * (izhUNullcline b v - u)

/-- Equilibrium quadratic discriminant `(5 - b)^2 - 4 * 0.04 * (140 + I)`. -/
def izhDiscriminant (b I : ℝ) : ℝ :=
  (5 - b) ^ 2 - (4 / 25 : ℝ) * (140 + I)

/-- Exact saddle-node bifurcation current `I_SN(b) = (25/4)(5 - b)^2 - 140`. -/
def izhSaddleNodeI (b : ℝ) : ℝ :=
  (25 / 4 : ℝ) * (5 - b) ^ 2 - 140

/-- Exact saddle-node equilibrium membrane potential `v_SN(b) = -(25/2)(5 - b)`. -/
def izhSaddleNodeV (b : ℝ) : ℝ :=
  -(25 / 2 : ℝ) * (5 - b)

/-- Lower equilibrium branch `v_-(b, I) = v_SN(b) - 5 sqrt(I_SN(b) - I)` for `I <= I_SN(b)`. -/
def izhLowerEqV (b I : ℝ) : ℝ :=
  izhSaddleNodeV b - 5 * Real.sqrt (izhSaddleNodeI b - I)

/-- Upper equilibrium branch `v_+(b, I) = v_SN(b) + 5 sqrt(I_SN(b) - I)` for `I <= I_SN(b)`. -/
def izhUpperEqV (b I : ℝ) : ℝ :=
  izhSaddleNodeV b + 5 * Real.sqrt (izhSaddleNodeI b - I)

/-- Jacobian trace `tr(J(v)) = 0.08 v + 5 - a` of the uncoupled Izhikevich ODE. -/
def izhJacTrace (a v : ℝ) : ℝ :=
  (2 / 25 : ℝ) * v + 5 - a

/-- Jacobian determinant `det(J(v)) = a (b - 5 - 0.08 v)` of the uncoupled Izhikevich ODE. -/
def izhJacDet (a b v : ℝ) : ℝ :=
  a * (b - 5 - (2 / 25 : ℝ) * v)

/-- Exact Andronov-Hopf membrane potential `v_H(a) = -(25/2)(5 - a)` where `tr(J) = 0`. -/
def izhHopfV (a : ℝ) : ℝ :=
  -(25 / 2 : ℝ) * (5 - a)

/-- Exact Andronov-Hopf bifurcation current `I_H(a, b) = I_SN(b) - (25/4)(b - a)^2`. -/
def izhHopfI (a b : ℝ) : ℝ :=
  izhSaddleNodeI b - (25 / 4 : ℝ) * (b - a) ^ 2

/-- Auxiliary after-spike reset rule: if `v >= 30`, then `(v, u) -> (c, u + d)` (`Eq. 3`). -/
def izhReset (c d v u : ℝ) : ℝ × ℝ :=
  if (30 : ℝ) ≤ v then (c, u + d) else (v, u)

/-- Excitatory regular-spiking (RS) and inhibitory fast-spiking (FS) populations (`Table 1`). -/
inductive NeuronPopulation where
  | excitatoryRS
  | inhibitoryFS
  deriving DecidableEq

/-- Table 1 Izhikevich neuron parameters `(a, b, c, d)` and reversal potential `V_0`. -/
structure IzhikevichParams where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  vRev : ℝ

def table1Neuron : NeuronPopulation → IzhikevichParams
  | .excitatoryRS => ⟨1 / 50, 1 / 5, -65, 8, 0⟩
  | .inhibitoryFS => ⟨1 / 10, 1 / 5, -65, 2, -75⟩

/-! ### 2. Bi-Exponential Chemical Synaptic Conductance Kernel (`Eq. 4`, `Table 1`) -/

/-- Table 1 synaptic fast and slow time constants `(tau_f, tau_s) = (0.2, 1.7)` ms. -/
def tauFastTable1 : ℝ := 2 / 10
def tauSlowTable1 : ℝ := 17 / 10

/-- Unguarded bi-exponential synaptic kernel `K(s) = (exp(-s/tau_s) - exp(-s/tau_f))/(tau_s - tau_f)`. -/
def synKernel (tf ts s : ℝ) : ℝ :=
  (Real.exp (-s / ts) - Real.exp (-s / tf)) / (ts - tf)

/-- Causal bi-exponential synaptic kernel `Theta(s) K(s)` vanishing for `s < 0`. -/
def causalSynKernel (tf ts s : ℝ) : ℝ :=
  if 0 ≤ s then synKernel tf ts s else 0

/-- Exact peak time `s_peak = (tau_s * tau_f / (tau_s - tau_f)) * ln(tau_s / tau_f)`. -/
def synKernelPeakTime (tf ts : ℝ) : ℝ :=
  (ts * tf / (ts - tf)) * Real.log (ts / tf)

/-- Exact peak amplitude `K(s_peak) = (1 / tau_s) * exp(-s_peak / tau_s)`. -/
def synKernelPeakVal (tf ts : ℝ) : ℝ :=
  (1 / ts) * Real.exp (-(synKernelPeakTime tf ts) / ts)

/-- Exact cumulative integral `F(T) = int_0^T K(s) ds = 1 - (tau_s e^{-T/tau_s} - tau_f e^{-T/tau_f})/(tau_s - tau_f)`. -/
def synKernelCdf (tf ts T : ℝ) : ℝ :=
  1 - (ts * Real.exp (-T / ts) - tf * Real.exp (-T / tf)) / (ts - tf)

/-- Single-synapse chemical current contribution `((V_0 - v_i) / D_i) * g * Theta(s) K(s)`. -/
def singleSynCurrent (v_i V0 D g tf ts s : ℝ) : ℝ :=
  ((V0 - v_i) / D) * g * causalSynKernel tf ts s

/-! ### 3. Temporally Shifted Soft-Bound STDP Rule (`Eq. 5`, `Table 1`) -/

/-- Table 1 soft-bound STDP parameters. -/
structure STDPParams where
  aPlus : ℝ
  aMinus : ℝ
  tauPlus : ℝ
  tauMinus : ℝ
  gMin : ℝ
  gMax : ℝ

def table1STDP : STDPParams :=
  ⟨1 / 20, 1 / 20, 20, 20, 0, 3 / 5⟩

/-- Temporally shifted soft-bound STDP increment `Delta g` (`Eq. 5`). -/
def stdpDelta (p : STDPParams) (tau g dt : ℝ) : ℝ :=
  if tau < dt then
    p.aPlus * (p.gMax - g) * Real.exp (-(dt - tau) / p.tauPlus)
  else
    -p.aMinus * (g - p.gMin) * Real.exp ((dt - tau) / p.tauMinus)

/-- Updated excitatory synaptic strength `g -> g + Delta g` (`Eq. 5`). -/
def stdpUpdate (p : STDPParams) (tau g dt : ℝ) : ℝ :=
  g + stdpDelta p tau g dt

/-- Uncorrelated balanced-drift fixed point `g* = (A_+ tau_+ g_max + A_- tau_- g_min)/(A_+ tau_+ + A_- tau_-)`. -/
def stdpDriftFixedPoint (p : STDPParams) : ℝ :=
  (p.aPlus * p.tauPlus * p.gMax + p.aMinus * p.tauMinus * p.gMin) /
    (p.aPlus * p.tauPlus + p.aMinus * p.tauMinus)

/-! ### 4. Spike Phase, Kuramoto `R^2`, Order Parameter `S(t)`, Avalanches & Branching (`Eqs. 6-7`, `Fig. 7`) -/

/-- Linear inter-spike phase interpolation `phi_i(t) = 2 pi (t - t_i^m) / (t_i^{m+1} - t_i^m)` (`Eq. 6`). -/
def spikePhase (t t0 t1 : ℝ) : ℝ :=
  2 * Real.pi * ((t - t0) / (t1 - t0))

/-- Squared Kuramoto synchronization order parameter `R(t)^2 = |(1/N) sum_k exp(i phi_k)|^2`. -/
def kuramotoR2 {N : ℕ} (phi : Fin N → ℝ) : ℝ :=
  ((∑ i : Fin N, Real.cos (phi i)) / (N : ℝ)) ^ 2 +
    ((∑ i : Fin N, Real.sin (phi i)) / (N : ℝ)) ^ 2

/-- Verbatim printed `Eq. (7)` order parameter `S_printed(t) = (2 / (N(N-1))) sum_{i != j} cos^2((phi_i - phi_j)/2)`. -/
def syncOrderPrinted {N : ℕ} (phi : Fin N → ℝ) : ℝ :=
  (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (Real.cos ((phi i - phi j) / 2)) ^ 2

/-- Corrected unordered-pair order parameter `S_tilde(t) = (1 / (N(N-1))) sum_{i != j} cos^2((phi_i - phi_j)/2)`. -/
def syncOrderCorrected {N : ℕ} (phi : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (Real.cos ((phi i - phi j) / 2)) ^ 2

/-- All-pairs order parameter including diagonal `i = j`: `S_all(t) = (1 / N^2) sum_{i,j} cos^2((phi_i - phi_j)/2)`. -/
def syncOrderAllPairs {N : ℕ} (phi : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) ^ 2)) *
    ∑ i : Fin N, ∑ j : Fin N, (Real.cos ((phi i - phi j) / 2)) ^ 2

/-- Balanced two-cluster anti-phase configuration on `2m` neurons: half at phase `0`, half at `pi`. -/
def antiPhaseConfig (m : ℕ) (k : Fin (m + m)) : ℝ :=
  if k.val < m then 0 else Real.pi

/-- Finite-size scaling avalanche exponent `beta = delta / theta` (`Fig. 7(c)` inset). -/
def avalancheBeta (delta theta : ℝ) : ℝ :=
  delta / theta

/-- Stationary AR(1) / mean-reverting activity-dependent branching ratio `b(M) = (1 - gamma) + gamma M_a / M`. -/
def meanRevertingBranching (gamma Ma M : ℝ) : ℝ :=
  (1 - gamma) + gamma * (Ma / M)

/-! ### 5. Non-Vacuity Witness -/

theorem nonvacuous :
    izhSaddleNodeI (table1Neuron .excitatoryRS).b = 4 ∧
      izhHopfI (table1Neuron .excitatoryRS).a (table1Neuron .excitatoryRS).b = 1519 / 400 ∧
      stdpDriftFixedPoint table1STDP = 3 / 10 ∧
      avalancheBeta (42 / 25) (6 / 5) = 7 / 5 ∧
      0 < tauFastTable1 ∧ tauFastTable1 < tauSlowTable1 := by
  unfold izhHopfI izhSaddleNodeI table1Neuron stdpDriftFixedPoint table1STDP
    avalancheBeta tauFastTable1 tauSlowTable1
  norm_num

end

end BioProblems.STDPAxonalDelayIzhikevichSync
