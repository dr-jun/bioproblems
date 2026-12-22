import Mathlib

namespace BioProblems.Statements.InflammationVariance

/- PMC9549404 · Eqs. (1)–(9), Table 2, final population model -/
noncomputable def cl (x η : ℝ) := 4.34 * Real.exp (-0.135 * (x / 43.6)) * Real.exp η
noncomputable def vol (η : ℝ) := 97.4 * Real.exp η
theorem nonvacuous : cl 0 0 = 4.34 ∧ vol 0 = 97.4 := by norm_num [cl,vol]

end BioProblems.Statements.InflammationVariance
