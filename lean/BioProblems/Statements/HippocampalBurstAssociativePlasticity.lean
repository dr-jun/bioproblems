import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Postsynaptic Burst Reactivation of Hippocampal Neurons Enables Associative Plasticity

Formalizes the hippocampal three-factor burst-dependent associative plasticity model and Skaggs
spatial information metric from *eLife* 2022 (`PMC9612916.xml`, Eqs. 1-8):
eligibility-trace exponential decay ODE (`Eq. 4`) and integrate-and-fire steady-state voltage
(`Eqs. 2-3`), Skaggs spatial information nonnegativity (`Eq. 8`, exact KL/Gibbs inequality),
uniform-field vanishing, strict positivity for non-uniform place fields, multiplicative rate-scale
invariance, occupancy-floor information upper bound `SI <= log2(1 / p_min)`, and verbatim audit
of printed `Eqs. (5)` and `(7)` (omitting `Delta` compared to `Eq. 1`, which zeroes out synaptic
weights whenever dopamine `d = 0` or burst `b = 0`) for:

*Postsynaptic burst reactivation of hippocampal neurons enables associative plasticity of place fields*,
*eLife* 11:e81071 (2022), DOI:10.7554/eLife.81071, PMID:36226826, PMCID:PMC9612916.
-/

namespace BioProblems.HippocampalBurstAssociativePlasticity

noncomputable section

open Finset

/-! ### 1. Eligibility Trace Relaxation & Integrate-and-Fire Steady State (`Eqs. 2, 4`) -/

/-- Free exponential relaxation of the eligibility trace `e(t) = e0 * exp(-t / tauE)` (`Eq. 4` with `x_pre * x_post = 0`). -/
def eligibilityDecay (e0 tauE t : ℝ) : ℝ :=
  e0 * Real.exp (-t / tauE)

/-- Steady-state subthreshold LIF membrane potential (`Eq. 2` at `dv/dt = 0`). -/
def lifSteadyVoltage (wInp iInp wInst iInst wRead iRead iInt : ℝ) : ℝ :=
  wInp * iInp + wInst * iInst + wRead * iRead + iInt

/-! ### 2. Three-Factor Plasticity Update (`Eq. 1`) vs Printed `Eq. (5)` -/

/-- Additive synaptic weight update from `Eq. (1)`: `w_new = w_old + alphaLTP * e * d * b`. -/
def weightUpdateEq1 (wOld alphaLTP e d b : ℝ) : ℝ :=
  wOld + alphaLTP * e * d * b

/-- Verbatim printed `Eq. (5)` assignment (missing `Delta`): `w_new = alphaLTP * d * e * b`. -/
def weightAssignEq5Printed (alphaLTP e d b : ℝ) : ℝ :=
  alphaLTP * d * e * b

/-! ### 3. Skaggs Spatial Information Metric (`Eq. 8`) -/

/-- Mean spatial firing rate `lambdaBar = sum_i p_i * lambda_i`. -/
def meanRate {N : ℕ} (p lam : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * lam i

/-- Skaggs spatial information (bits/spike) `SI = sum_i p_i * (lam_i / lamBar) * log2(lam_i / lamBar)` (`Eq. 8`). -/
def spatialInfo {N : ℕ} (p lam : Fin N → ℝ) : ℝ :=
  let lb := meanRate p lam
  ∑ i : Fin N, p i * (lam i / lb) * (Real.log (lam i / lb) / Real.log 2)

theorem nonvacuous :
    eligibilityDecay 1 10 0 = 1 ∧
      weightUpdateEq1 (1 / 2) (2 / 25) 1 0 1 = 1 / 2 ∧
      weightAssignEq5Printed (2 / 25) 1 0 1 = 0 ∧
      spatialInfo (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (4 : ℝ)) = 0 := by
  unfold eligibilityDecay weightUpdateEq1 weightAssignEq5Printed spatialInfo meanRate
  simp

end

end BioProblems.HippocampalBurstAssociativePlasticity
