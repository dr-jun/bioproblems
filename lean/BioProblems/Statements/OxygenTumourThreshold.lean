import Mathlib

namespace BioProblems.Statements.OxygenTumourThreshold

/- PMC10703000, Eqs. 2.1–2.2, hypoxia and combination treatment model · https://doi.org/10.3934/mbe.2023783 -/
noncomputable def saddle (k a b m : ℝ) := a*(b-k)/(m*k)
theorem nonvacuous : saddle 1 1 2 1 = 1 := by norm_num [saddle]

end BioProblems.Statements.OxygenTumourThreshold
