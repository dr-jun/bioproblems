import Mathlib

namespace BioProblems.Statements.TumorSmoothSwitch

noncomputable section

/- PMC4148196, Eq. (1) and inline e004. a = a₀, b = a₁, v = V₀. -/
def early (a v t : ℝ) := v * Real.exp (a*t)
def late (a b v τ t : ℝ) := early a v τ + b * (t-τ)
def switchTime (a b v : ℝ) := Real.log (b/(a*v)) / a
def MatchSlope (a b v t : ℝ) := a * early a v t = b

theorem nonvacuous : MatchSlope 2 6 3 0 ∧ early 2 3 0 = 3 := by
  norm_num [MatchSlope, early]

end

end BioProblems.Statements.TumorSmoothSwitch
