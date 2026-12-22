import Mathlib

namespace BioProblems.Statements.MuscleDomeConstraint

/- PMC9839757 · Methods Eqs. (1)–(10), Supplementary Figs. 3 and 6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9839757/ -/
noncomputable def diskElement (R v s c : ℝ) := R^2*s^2*(R*s-v*c)
noncomputable def endpoint (R v s c : ℝ) := 3*R^2*v*s^2*c + R^3*(2*s*c^2-s^3)

theorem nonvacuous : diskElement 1 0 1 0 = 1 := by norm_num [diskElement]

end BioProblems.Statements.MuscleDomeConstraint
