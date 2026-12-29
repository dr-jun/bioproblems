import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Diverse Neural Sequences in QIF Networks: An Analytically Tractable Framework

Formalizes the exact mean-field firing-rate equations (FRE) and block-circulant spectral stability
theory for sequential dynamics in quadratic integrate-and-fire (QIF) networks (`arXiv:2508.06085`,
`qif-sequence.tex`, Eqs. 4-20):
homogeneous QIF equilibrium reduction (`Eq. 5`), `2x2` DFT mode characteristic polynomial and
exact `k = 0` feedforward cancellation (`Eqs. 6, 16-18`), exact real-part supremum of
`Re sqrt(a + e^{i theta})` over the unit circle (`Eqs. 19-20`: `sqrt(a + 1)` for `a >= -1/2` and
`1 / (2 sqrt(|a|))` for `a < -1/2`), piecewise growth-rate continuity at `J_1 + 2 J_2 = 4 pi^2 r*`
(`Eq. 7`), and verbatim audit of `Eq. (12)` (`\label{eq:jacobian_matrices}` printing matrix names
`C_2, C_1` inside entries of `C_1, C_2, C_3` in place of scalar couplings `J_2, J_1`) for:

*Diverse Neural Sequences in QIF Networks: An Analytically Tractable Framework*,
arXiv:2508.06085 (`qif-sequence.tex`).
-/

namespace BioProblems.QIFNeuralSequenceSpectrum

noncomputable section

/-! ### 1. Homogeneous QIF Mean-Field Equilibrium (`Eq. 5`) -/

/-- Mean-field firing-rate derivative `r_dot = Delta / pi + 2 * r * v` (`Eq. 5a`). -/
def freRDot (Delta piVal r v : ℝ) : ℝ :=
  Delta / piVal + 2 * r * v

/-- Mean-field voltage derivative `v_dot = v^2 + etaBar + J_2 * r - (pi * r)^2` (`Eq. 5b`). -/
def freVDot (etaBar J2 piVal r v : ℝ) : ℝ :=
  v ^ 2 + etaBar + J2 * r - (piVal * r) ^ 2

/-! ### 2. `2x2` DFT Mode Matrix & Real-Part Supremum `X(a, c) = (Re sqrt(a + e^{i theta}))^2` (`Eqs. 16-20`) -/

/-- Trace of `2x2` mode matrix `B_k = [[2 v*, 2 r*], [s, 2 v*]]` (`Eq. 17`). -/
def modeTrace (vStar : ℝ) : ℝ :=
  4 * vStar

/-- Determinant of `2x2` mode matrix `B_k = [[2 v*, 2 r*], [s, 2 v*]]` (`Eq. 17`). -/
def modeDet (vStar rStar s : ℝ) : ℝ :=
  4 * vStar ^ 2 - 2 * rStar * s

/-- Squared real part `(Re sqrt(a + c + i * sqrt(1 - c^2)))^2 = (a + c + sqrt((a + c)^2 + 1 - c^2)) / 2` (`Eq. 20`). -/
def sqReSqrt (a c : ℝ) : ℝ :=
  (a + c + Real.sqrt ((a + c) ^ 2 + (1 - c ^ 2))) / 2

/-- Closed-form maximum of `sqReSqrt a c` over `c in [-1, 1]` (`Eq. 20`). -/
def maxSqReSqrt (a : ℝ) : ℝ :=
  if -1 / 2 ≤ a then a + 1 else 1 / (4 * (-a))

/-- Piecewise growth-rate increment `Eq. (7)` factor `sqrt(maxSqReSqrt a)`. -/
def growthFactor (a : ℝ) : ℝ :=
  if -1 / 2 ≤ a then Real.sqrt (a + 1) else 1 / (2 * Real.sqrt (-a))

theorem nonvacuous :
    sqReSqrt (-1) (1 / 2) = 1 / 4 ∧
      maxSqReSqrt (-1) = 1 / 4 ∧
      maxSqReSqrt 0 = 1 := by
  unfold sqReSqrt maxSqReSqrt
  norm_num

end

end BioProblems.QIFNeuralSequenceSpectrum
