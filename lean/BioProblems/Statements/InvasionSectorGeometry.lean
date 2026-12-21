import Mathlib

namespace BioProblems.Statements.InvasionSectorGeometry

/- PMC3245298, Eqs. 1–2, Fig. 4c, Fig. 5c and Table 2 · https://doi.org/10.1371/journal.pcbi.1002314 -/
noncomputable def areas (t : ℝ) := ((2+3*t)/(1+t))^2 - 1
theorem nonvacuous : areas 0 = 3 := by norm_num [areas]

end BioProblems.Statements.InvasionSectorGeometry
