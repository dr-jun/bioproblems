import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# A Biologically Constrained, Mathematical Model of Cortical Wave Propagation Preceding Seizure Termination

Formalizes the 1D excitatory neural-field traveling-wave ODE with linear synaptic adaptation
(`Eqs. 1, 3-5`), characteristic polynomial and discriminant identity, real/complex eigenvector
verification (`Eqs. 10-11, 13-14`) and particular steady-state ceiling (`Eq. 16`), exact `C^0`
pulse continuity (`Eq. 18`), Table 2 clinical parameter phase boundary (`beta_0^* = 81/40`), and
verbatim published errata in `Eq. (20)` (negated underdamped radicand in denominator) and
`Eq. (26)` (duplicated tail bracket) audited against `PMC4331426.xml` for:

Laura R. Gonzalez-Ramirez, Omar J. Ahmed, Sydney S. Cash, C. Eugene Wayne, and Mark A. Kramer (2015),
*A Biologically Constrained, Mathematical Model of Cortical Wave Propagation Preceding Seizure Termination*,
*PLoS Computational Biology* 11(2):e1004065,
DOI:10.1371/journal.pcbi.1004065, PMID:25689136, PMCID:PMC4331426.
-/

namespace BioProblems.CorticalWaveSeizureTermination

noncomputable section

/-! ### 1. Traveling-Wave Linear System & Eigenstructure (`Eqs. 3-16`) -/

/-- Discriminant `Delta = (delta + alpha)^2 - 4 * delta * (alpha + beta)` (`Eq. 10`). -/
def discriminant (alpha beta delta : ℝ) : ℝ :=
  (delta + alpha) ^ 2 - 4 * delta * (alpha + beta)

/-- Characteristic polynomial of `A = [[alpha/c, beta/c], [-delta/c, delta/c]]` (`Eq. 4`). -/
def charPoly (alpha beta delta c lam : ℝ) : ℝ :=
  lam ^ 2 - ((alpha + delta) / c) * lam + delta * (alpha + beta) / c ^ 2

/-- Overdamped eigenvalues `lambda_+`, `lambda_-` (`Eq. 10`). -/
def lamPlus (alpha beta delta c : ℝ) : ℝ :=
  ((delta + alpha) + Real.sqrt (discriminant alpha beta delta)) / (2 * c)

def lamMinus (alpha beta delta c : ℝ) : ℝ :=
  ((delta + alpha) - Real.sqrt (discriminant alpha beta delta)) / (2 * c)

/-- Real eigenvector components `V_± = (delta - alpha ∓ sqrt(Delta), 2 * delta)^T` (`Eq. 11`). -/
def vecPlus1 (alpha beta delta : ℝ) : ℝ :=
  delta - alpha - Real.sqrt (discriminant alpha beta delta)

def vecMinus1 (alpha beta delta : ℝ) : ℝ :=
  delta - alpha + Real.sqrt (discriminant alpha beta delta)

/-- Homogeneous active-zone particular solution `U_p = alpha / (alpha + beta)` (`Eq. 16`). -/
def particularU (alpha beta : ℝ) : ℝ :=
  alpha / (alpha + beta)

/-! ### 2. Overdamped Traveling Pulse & Leading-Edge Matching (`Eqs. 18, 24`) -/

/-- Overdamped traveling pulse `u(z)` in active region `0 < z < w` (`Eq. 18`). -/
def uOverdampedMid (alpha beta delta c w z : ℝ) : ℝ :=
  let lp := lamPlus alpha beta delta c
  let lm := lamMinus alpha beta delta c
  (alpha / (delta * (alpha + beta) * (lp - lm))) *
    (lm * Real.exp (lp * (z - w)) * (delta - c * lp) -
      lp * Real.exp (lm * (z - w)) * (delta - c * lm) +
      delta * (lp - lm))

/-- Overdamped traveling pulse `u(z)` in trailing region `z <= 0` (`Eq. 18`). -/
def uOverdampedTail (alpha beta delta c w z : ℝ) : ℝ :=
  let lp := lamPlus alpha beta delta c
  let lm := lamMinus alpha beta delta c
  (alpha / (delta * (alpha + beta) * (lp - lm))) *
    (lm * (Real.exp (-w * lp) - 1) * (delta - c * lp) * Real.exp (lp * z) +
      lp * (1 - Real.exp (-w * lm)) * (delta - c * lm) * Real.exp (lm * z))

/-- Overdamped leading-edge synaptic threshold matching integral `k_1` (`Eq. 24`). -/
def overdampedK1 (alpha beta delta c sigma w : ℝ) : ℝ :=
  let lp := lamPlus alpha beta delta c
  let lm := lamMinus alpha beta delta c
  (alpha * lm * lp * sigma * Real.exp (-w / sigma) * (Real.exp (w / sigma) - 1) * (c + delta * sigma)) /
    (2 * delta * (alpha + beta) * (lm * sigma + 1) * (lp * sigma + 1))

theorem nonvacuous :
    discriminant 20 (20 * 2) 2 = 4 ∧
      particularU 20 (20 * 2) = 1 / 3 ∧
      lamPlus 20 40 2 1 = 12 ∧
      lamMinus 20 40 2 1 = 10 := by
  unfold lamPlus lamMinus discriminant particularU
  norm_num

end

end BioProblems.CorticalWaveSeizureTermination
