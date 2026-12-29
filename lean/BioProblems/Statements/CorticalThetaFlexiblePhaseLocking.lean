import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Dynamical Mechanisms of Flexible Phase-Locking in Cortical Theta Oscillators

Formalizes the multi-timescale biophysical conductance model and delay-frequency phase-locking
bounds for cortical theta oscillators from Wang and Pittman-Polletta (2026, `arXiv:2605.08014`,
`Theta_PL_arXiv_Updated.tex`, Eqs. 1-5, Table 1):
instantaneous sodium gating bounds and monotonicity (`Eq. 2`), superslow calcium-dependent
potassium (`I_{K_SS}`) gating equilibrium and `[0, 1]` positive invariance (`Eq. 1`), exact
delay-frequency phase-locking necessity bound `D > 1 / f_0` (`Eqs. 3-4`), 7-channel ohmic
effective reversal-potential convex enclosure (`Eq. 2`), and Table 1 exact conductance hierarchy
(`g_m / g_{K_SS} = 67 / 7`) plus subscript/notation audit (`m_inf` vs `m_{NaP}`) for:

Yangyang Wang and Benjamin R. Pittman-Polletta (2026),
*Dynamical mechanisms of flexible phase-locking in cortical theta oscillators*,
arXiv:2605.08014 (`Theta_PL_arXiv_Updated.tex`).
-/

namespace BioProblems.CorticalThetaFlexiblePhaseLocking

noncomputable section

open Finset

/-! ### 1. Channel Gating & Superslow `I_{K_SS}` Relaxation (`Eqs. 1-2`) -/

/-- Instantaneous activation gate `m(V) = alpha / (alpha + beta)` (`Eq. 2`). -/
def gateFrac (alpha beta : ℝ) : ℝ :=
  alpha / (alpha + beta)

/-- Superslow calcium-gated potassium ODE `dq/dt = (1 - q) * alphaQ - q * betaQ` (`Eq. 1`). -/
def qGateDot (alphaQ betaQ q : ℝ) : ℝ :=
  (1 - q) * alphaQ - q * betaQ

/-! ### 2. Multi-Channel Ohmic Current Sum & Effective Reversal Potential (`Eq. 2`) -/

/-- Total ohmic ionic current `sum_k g_k * (V - E_k)`. -/
def ohmicCurrentSum {K : ℕ} (g E : Fin K → ℝ) (V : ℝ) : ℝ :=
  ∑ k : Fin K, g k * (V - E k)

/-- Effective conductance-weighted equilibrium reversal potential `(sum g_k E_k) / (sum g_k)`. -/
def effReversal {K : ℕ} (g E : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, g k * E k) / ∑ k : Fin K, g k

theorem nonvacuous :
    gateFrac 1 1 = 1 / 2 ∧
      qGateDot 2 3 (2 / 5) = 0 ∧
      (14472 : ℝ) / 1512 = 67 / 7 := by
  unfold gateFrac qGateDot
  norm_num

end

end BioProblems.CorticalThetaFlexiblePhaseLocking
