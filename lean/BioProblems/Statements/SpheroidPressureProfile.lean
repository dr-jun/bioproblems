import Mathlib

namespace BioProblems.Statements.SpheroidPressureProfile

/- arXiv:1111.5814, growth and growth2, Figs Growth curves and Surface model · https://arxiv.org/abs/1111.5814 -/
noncomputable def radius (r k a t : ℝ) : ℝ :=
  (r+3*a/k)*Real.exp (k*t/3) - 3*a/k

theorem nonvacuous : radius 4 (-1) 1 0 = 4 ∧ (3 : ℝ)>1 := by norm_num [radius]

end BioProblems.Statements.SpheroidPressureProfile
