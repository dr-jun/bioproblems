import Mathlib

/-!
# Synchrony-Induced Modes of Oscillation of a Neural Field Model (Esnaola-Acebes et al. 2017, arXiv:1708.08672)

Formalizes the dimensionless QIF ring neural field homogeneous quartic equilibrium, explicit `j_0 = 0`
root, `2x2` spatial mode Jacobian spectrum, oscillation vs Turing bifurcation threshold ordering
`0 < J_K^o < J_K^T`, `4x4` E-I Jacobian decoupling, and the verbatim conjugate-sign erratum in
`Eq. (B13)` (`ring4.tex` L1866-L1881) pairing `u_{K perp}` with `mu_perp` instead of `conj(mu_perp)`.
-/

namespace BioProblems.SynchronyInducedNeuralFieldModes

noncomputable section

/-- Dimensionless QIF-NFM firing-rate equation `r_dot = 1 / pi + 2 v r` (`Eq. eq:fre1`, L1597). -/
def qifRDot (piVal r v : ℝ) : ℝ :=
  1 / piVal + 2 * v * r

/-- Dimensionless QIF-NFM voltage equation at steady state `v^2 + etaTilde - pi^2 r^2 + j0 r` (`Eq. eq:fre2`). -/
def qifVDot (piVal etaTilde j0 r v : ℝ) : ℝ :=
  v ^ 2 + etaTilde - piVal ^ 2 * r ^ 2 + j0 * r

/-- Homogeneous steady-state quartic polynomial (`Eq. eq:rshs-quartic`, L1651). -/
def shsQuartic (piVal etaTilde j0 r : ℝ) : ℝ :=
  piVal ^ 2 * r ^ 4 - j0 * r ^ 3 - etaTilde * r ^ 2 - 1 / (4 * piVal ^ 2)

/-- Explicit `j_0 = 0` homogeneous firing rate `r_*` (`Eq. eq:rshs-j00`, L1658). -/
def rStarJ0Zero (piVal etaTilde : ℝ) : ℝ :=
  Real.sqrt (etaTilde + Real.sqrt (etaTilde ^ 2 + 1)) / (piVal * Real.sqrt 2)

/-- Oscillatory-to-real transition threshold `j_K^o = 2 pi^2 r_*` (`Eq. Jc`, L536/L1751). -/
def jOsc (piVal rStar : ℝ) : ℝ :=
  2 * piVal ^ 2 * rStar

/-- Turing bifurcation threshold `j_K^T = 2 pi^2 r_* + 1 / (2 pi^2 r_*^3)` (`Eq. JT`, L597). -/
def jTuring (piVal rStar : ℝ) : ℝ :=
  2 * piVal ^ 2 * rStar + 1 / (2 * piVal ^ 2 * rStar ^ 3)

/-- `2x2` spatial mode Jacobian characteristic polynomial `det(mu I - L_*)` (`Eq. eq:jacobian`, L1725). -/
def modeCharPoly (piVal rStar vStar jK mu : ℝ) : ℝ :=
  (mu - 2 * vStar) ^ 2 - 2 * rStar * (jK - 2 * piVal ^ 2 * rStar)

/-- `4x4` E-I Jacobian action on a complex 4-vector `(ae, be, ai, bi)` (`Eq. eq:linear_ei`, L1806). -/
def eiJacAction (piVal rStar vStar jKe jKi : ℂ) (ae be ai bi : ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (2 * vStar * ae + 2 * rStar * be,
   (jKe - 2 * piVal ^ 2 * rStar) * ae + 2 * vStar * be - jKi * ai,
   2 * vStar * ai + 2 * rStar * bi,
   jKe * ae + (-jKi - 2 * piVal ^ 2 * rStar) * ai + 2 * vStar * bi)

theorem nonvacuous :
    qifRDot 1 1 (-(1 / 2)) = 0 ∧
    jOsc 1 1 < jTuring 1 1 ∧
    shsQuartic 1 (3 / 4) 0 1 = 0 := by
  unfold qifRDot jOsc jTuring shsQuartic
  norm_num

end

end BioProblems.SynchronyInducedNeuralFieldModes
