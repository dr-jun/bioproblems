import Mathlib

namespace BioProblems.Statements.StromalSynchrony

/- eqs tonga, cip, zumpa and dinamite, Branching process models and correlations · https://arxiv.org/abs/2504.21818 -/
def renewal (m y f : ℝ) := f = 1-y+m*y*f
theorem nonvacuous : renewal 2 (1/4) (3/2) := by norm_num [renewal]

end BioProblems.Statements.StromalSynchrony
