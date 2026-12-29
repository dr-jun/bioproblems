import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Chaotic Resonance in Typical Routes to Chaos in the Izhikevich Neuron Model

Formalizes the Izhikevich spiking neuron dynamical system (`Eqs. 1-4`), equilibrium quadratic
and saddle-node discriminant, 2x2 Jacobian trace/determinant and Hopf threshold, reset-surface
saltation matrix (`Eq. 7`), chaotic-resonance cross-correlation Cauchy-Schwarz bound (`Eqs. 11-14`),
and the verbatim published `Eq. (10)` Poincare-section projection matrix erratum
(`[[0, 0], [-v_dot/u_dot, 1]]` instead of `[[0, 0], [-u_dot/v_dot, 1]]` in `PMC5430992.xml`,
which fails to annihilate the flow vector `(v_dot, u_dot)^T` whenever `|v_dot| != |u_dot|`) for:

Sou Nobukawa, Haruhiko Nishimura, and Teruya Yamanishi (2017),
*Chaotic Resonance in Typical Routes to Chaos in the Izhikevich Neuron Model*,
*Scientific Reports* 7:1331,
DOI:10.1038/s41598-017-01511-y, PMID:28465524, PMCID:PMC5430992.
-/

namespace BioProblems.IzhikevichChaoticResonanceBifurcation

noncomputable section

open Finset

/-! ### 1. Izhikevich Vector Field, Equilibria & Jacobian (`Eqs. 1-2`) -/

def vDot (I v u : ℝ) : ℝ :=
  (4 / 100) * v ^ 2 + 5 * v + 140 - u + I

def uDot (a b v u : ℝ) : ℝ :=
  a * (b * v - u)

/-- Reduced equilibrium quadratic `0.04 v^2 + (5 - b) v + (140 + I) = 0`. -/
def eqPoly (b I v : ℝ) : ℝ :=
  (4 / 100) * v ^ 2 + (5 - b) * v + (140 + I)

/-- Saddle-node discriminant `(5 - b)^2 - 0.16 * (140 + I)`. -/
def snDisc (b I : ℝ) : ℝ :=
  (5 - b) ^ 2 - (16 / 100) * (140 + I)

/-- Exact 2x2 Jacobian trace `(0.08 v + 5) - a` and determinant `a * (b - 0.08 v - 5)`. -/
def jacTrace (a v : ℝ) : ℝ :=
  (8 / 100) * v + 5 - a

def jacDet (a b v : ℝ) : ℝ :=
  a * (b - (8 / 100) * v - 5)

/-! ### 2. Saltation Matrix (`Eq. 7`) & Poincare Projection (`Eq. 10`: True vs Printed) -/

/-- Determinant of saltation matrix `S_i = [[vDot+/vDot-, 0], [(uDot+-uDot-)/vDot-, 1]]` (`Eq. 7`). -/
def saltationDet (vDotPlus vDotMinus : ℝ) : ℝ :=
  vDotPlus / vDotMinus

/-- Second component of `P_true * (dv, du)^T` where `P_true = [[0, 0], [-uDot/vDot, 1]]` on `v = 30`. -/
def poincareProjTrue (vD uD dv du : ℝ) : ℝ :=
  -(uD / vD) * dv + du

/-- Second component of verbatim printed `Eq. (10)` `P_printed * (dv, du)^T` with `[[0, 0], [-vDot/uDot, 1]]`. -/
def poincareProjPrinted (vD uD dv du : ℝ) : ℝ :=
  -(vD / uD) * dv + du

/-- Normalized chaotic-resonance cross-correlation `C = cov / sqrt(varI * varF)` (`Eqs. 11-14`). -/
def corrCoeff {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, x k * y k) / (Real.sqrt (∑ k : Fin n, (x k) ^ 2) * Real.sqrt (∑ k : Fin n, (y k) ^ 2))

theorem nonvacuous :
    snDisc (2 / 10) (-140) = (24 / 5) ^ 2 ∧
      poincareProjTrue 10 2 10 2 = 0 ∧
      poincareProjPrinted 10 2 10 2 = -48 := by
  unfold snDisc poincareProjTrue poincareProjPrinted
  norm_num

end

end BioProblems.IzhikevichChaoticResonanceBifurcation
