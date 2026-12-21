import Mathlib

namespace BioProblems.Statements.StemColonySwitch

/- PMC11178500, Fig. 7 and Methods Eqs 1–8 · https://doi.org/10.1038/s41556-024-01415-w -/
noncomputable def activity (z : ℝ) := 1/(1+z)
theorem nonvacuous : activity 1 = 1/2 := by norm_num [activity]

end BioProblems.Statements.StemColonySwitch
