import Mathlib

namespace BioProblems.Statements.BtkActivityIntegral

/- PMC5417014, Eqs. 1–4, Modeling target occupancy and efficacy · https://doi.org/10.1039/c6sc03306g -/
noncomputable def excess (y : ℝ) (g : ℝ → ℝ) (t : ℝ) := y*Real.exp (g t)
theorem nonvacuous : excess 2 (fun z => z) 0 = 2 := by norm_num [excess]

end BioProblems.Statements.BtkActivityIntegral
