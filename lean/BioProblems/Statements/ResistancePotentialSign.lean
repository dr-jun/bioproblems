import Mathlib

namespace BioProblems.Statements.ResistancePotentialSign

noncomputable section

/-! Iida & Okada, PMC11119661, (1)–(4). Freeze pseudotime.
A and B include the time gates. For Hill powers k=l=1 and common
half-saturation K, the activation and repression primitives in (4)
reduce to multiples of x-K log((x+K)/K). A constant offset is immaterial. -/
open Real

def drift (A B K c d x : ℝ) : ℝ := (A-B)*x/(x+K)+c-d*x

def printed (A B K c d x : ℝ) : ℝ :=
  (A-B)*(x-K*log (x+K))+c*x-d*x^2/2

def potential (g : ℝ → ℝ) (x : ℝ) : ℝ := -(∫ z in (0:ℝ)..x, g z)

def TargetSign : Prop :=
  ∀ A B K c d x : ℝ, 0 < K → 0 ≤ x →
    HasDerivAt (printed A B K c d) (drift A B K c d x) x

theorem nonvacuous : drift 2 1 1 1 1 1 = 1/2 ∧ drift 1 1 1 1 1 1 = 0 := by
  norm_num [drift]

end

end BioProblems.Statements.ResistancePotentialSign
