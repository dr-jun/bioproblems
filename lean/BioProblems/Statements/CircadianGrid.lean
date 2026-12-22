import Mathlib

namespace BioProblems.Statements.CircadianGrid

/- PMC13747884 · Circadian model and dosing-time objective, model-predicted SBP profiles and sensitivity analysis -/
noncomputable def clockCost (m v : ℝ) := 0.7*m+0.3*v
theorem nonvacuous : clockCost 120 10 = 87 := by norm_num [clockCost]

end BioProblems.Statements.CircadianGrid
