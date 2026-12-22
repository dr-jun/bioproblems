import Mathlib

namespace BioProblems.Statements.ThyrotropinProxy

/- PMC5818467 · Results and Discussion, optimized rhTSH formula and regression · https://pmc.ncbi.nlm.nih.gov/articles/PMC5818467/ -/
noncomputable def fitted (z : ℝ) := Real.exp (58/10-7/10000*z)
noncomputable def inverseFit (z : ℝ) := 180 / fitted z
noncomputable def response (m d : ℝ) (n : ℕ) := m * (d/(18/10))^n

theorem nonvacuous : response 90 (18/10) 1 = 90 := by norm_num [response]

end BioProblems.Statements.ThyrotropinProxy
