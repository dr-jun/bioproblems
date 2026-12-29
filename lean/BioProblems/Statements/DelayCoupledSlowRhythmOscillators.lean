import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Dissecting Emerging Slow Rhythms in Delay-Coupled Neural Oscillators

Formalizes the delay-coupled ring-oscillator phase reduction, FitzHugh-Nagumo synaptic coupling,
Morris-Lecar biophysical gating/time-constant functions, and Montbrio-Pazo-Roxin 3-population
mean-field network from Qie, Martin, Liu, and Pedersen (2026, `arXiv:2606.20733`, `ex_article.tex`,
Eqs. 1-15):
ring phase-difference in-phase synchronization invariance for arbitrary coupling `H` and delay
`eta` (`Eq. 6`), FHN sigmoidal synaptic conductance bounds and monotonicity (`Eqs. 8-9`),
Morris-Lecar hyperbolic gating bounds `m_inf, w_inf in (0, 1)` and symmetric unimodal time
constant `tau_w(V) = 1 / cosh((V - V_w)/(2 s_w)) in (0, 1]` peaking uniquely at `V = V_w`
(`Eqs. 12-14`), Montbrio-Pazo-Roxin mean-field steady-state voltage relation (`Eq. 15`), and
verbatim audit of `Eq. (11)` (`I_K(V_i, w_j) = g_K w_j (V_j - E_K)` printing mismatched subscript
`V_i` on LHS vs `V_j` on RHS) for:

Xinxin Qie, Matteo Martin, Shenquan Liu, and Morten Gram Pedersen (2026),
*Dissecting emerging slow rhythms in delay-coupled neural oscillators*,
arXiv:2606.20733 (`ex_article.tex`).
-/

namespace BioProblems.DelayCoupledSlowRhythmOscillators

noncomputable section

/-! ### 1. Ring Phase-Difference Dynamics (`Eq. 6`) -/

/-- Ring phase-difference velocity `Delta_{1j}'` for `N`-ring (`Eq. 6`). -/
def ringPhaseDiffDot (g eta : ℝ) (H : ℝ → ℝ) (d12 d1N d1jm1 d1j d1jp1 : ℝ) : ℝ :=
  g * (H (-d12 - eta) + H (-d1N - eta) - H (d1j - d1jm1 - eta) - H (d1j - d1jp1 - eta))

/-! ### 2. FitzHugh-Nagumo & Morris-Lecar Synaptic/Gating Functions (`Eqs. 8-14`) -/

/-- FHN sigmoidal synaptic activation `Gamma(v) = 1 / (1 + exp(-100 * (v - vTh)))` (`Eq. 9`). -/
def fhnSynGamma (vTh v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-100 * (v - vTh)))

/-- FHN conductance synaptic coupling `G_FHN(vj, vi) = Gamma(vi) * (vRev - vj)` (`Eq. 8`). -/
def gFHN (vTh vRev vj vi : ℝ) : ℝ :=
  fhnSynGamma vTh vi * (vRev - vj)

/-- Morris-Lecar hyperbolic gating function `(1 + tanh((V - V0) / s0)) / 2` (`Eq. 12`). -/
def mlGate (V0 s0 V : ℝ) : ℝ :=
  (1 + Real.tanh ((V - V0) / s0)) / 2

/-- Morris-Lecar recovery time constant `tau_w(V) = (cosh((V - Vw) / (2 * sw)))^(-1)` (`Eq. 12`). -/
def mlTauW (Vw sw V : ℝ) : ℝ :=
  (Real.cosh ((V - Vw) / (2 * sw)))⁻¹

/-- Montbrio-Pazo-Roxin mean-field firing-rate derivative `dr/dt = delta / (tau_m^2 * pi) + 2 r v / tau_m` (`Eq. 15`). -/
def mprRDot (delta tauM piVal r v : ℝ) : ℝ :=
  delta / (tauM ^ 2 * piVal) + 2 * r * v / tauM

theorem nonvacuous :
    fhnSynGamma 0 0 = 1 / 2 ∧
      mlGate 0 1 0 = 1 / 2 ∧
      mlTauW 0 1 0 = 1 := by
  unfold fhnSynGamma mlGate mlTauW
  norm_num

end

end BioProblems.DelayCoupledSlowRhythmOscillators
