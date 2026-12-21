import Mathlib

namespace BioProblems.Statements.MorphineRenalPlateau

/- PMC5488155, Tables 2 and 3 notes b–e, Fig 3, treatment failure comparison · https://doi.org/10.1007/s40262-016-0471-7 -/
noncomputable def cl (w g : ℝ) : ℝ :=
  (471/100)*w*(1+ (128/10000)*(min g 90-81))

theorem nonvacuous : cl 1 81 = 471/100 ∧ cl 1 33 > 0 := by norm_num [cl]

end BioProblems.Statements.MorphineRenalPlateau
