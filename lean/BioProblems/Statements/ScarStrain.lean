import Mathlib

namespace BioProblems.Statements.ScarStrain

/- PMC7248062 · Fig. 8, mechanical testing, deformation gradient and Eq. (1) with endpoint formulas -/
noncomputable def scarRate (a b m v p : ℝ) :=
  a*p/(b*(a+b))+(b-a)*v/(a*b)-b*m/(a*(a+b))
theorem nonvacuous : scarRate 2 3 4 0 9 = 0 ∧ scarRate 2 3 (-8) 0 27 = 6 := by
  norm_num [scarRate]

end BioProblems.Statements.ScarStrain
