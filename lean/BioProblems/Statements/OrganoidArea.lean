import Mathlib

namespace BioProblems.Statements.OrganoidArea

/- eq:energy1, eq:apicobasal_term, eq:redvol and eq:redvol_semianalytical · https://arxiv.org/abs/1910.11919 -/
noncomputable def energy (t : ℝ) := 1/t^2 + 2*t
theorem nonvacuous : energy 1 = 3 := by norm_num [energy]

end BioProblems.Statements.OrganoidArea
