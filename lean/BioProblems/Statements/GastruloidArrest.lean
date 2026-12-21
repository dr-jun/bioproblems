import Mathlib

namespace BioProblems.Statements.GastruloidArrest

/- eq:activator, eq:repressor, eq:boundary_a/b, Figs 1 and 3 · https://arxiv.org/abs/2507.18887 -/
noncomputable def production (a b : ℝ) (n : ℕ) := a^n/(a^n+b^n)
theorem nonvacuous : production 1 1 1 = 1/2 := by norm_num [production]

end BioProblems.Statements.GastruloidArrest
