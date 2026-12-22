import Mathlib

namespace BioProblems.Statements.SalivaryExposure

/- PMC13648163 · Exposure-response equation, Figs. 2–5 and Table 2 -/
noncomputable def salivaryChange (a b : ℝ) := 100*(a-b)/b
theorem nonvacuous : salivaryChange 3 2 = 50 := by norm_num [salivaryChange]

end BioProblems.Statements.SalivaryExposure
