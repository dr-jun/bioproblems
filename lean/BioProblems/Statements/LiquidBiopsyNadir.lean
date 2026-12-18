import Mathlib

namespace BioProblems.Statements.LiquidBiopsyNadir

noncomputable section

/- PMC6380469, Eqs. (1) and (2). s, r are initial sizes and a, b are positive rates. -/
def burden (s r a b t : ℝ) := s*Real.exp (-a*t) + r*Real.exp (b*t)
def growthSlope (s r a b t : ℝ) := b*r*Real.exp (b*t) - a*s*Real.exp (-a*t)
def nadir (s r a b : ℝ) := Real.log (a*s/(b*r))/(a+b)

theorem nonvacuous : burden 3 1 1 1 0 = 4 ∧ growthSlope 3 1 1 1 0 = -2 := by
  norm_num [burden, growthSlope]

end

end BioProblems.Statements.LiquidBiopsyNadir
