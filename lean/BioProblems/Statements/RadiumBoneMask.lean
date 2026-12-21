import Mathlib

namespace BioProblems.Statements.RadiumBoneMask

/- PMC7325060, Eqs 2–8, Fig. 4 and calibration text · https://doi.org/10.1186/s12885-020-07084-w -/
noncomputable def mask (t u : ℝ) := Real.exp (-t/u)
theorem nonvacuous : mask 0 11 = 1 := by norm_num [mask]

end BioProblems.Statements.RadiumBoneMask
