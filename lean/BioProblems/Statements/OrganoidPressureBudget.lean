import Mathlib

namespace BioProblems.Statements.OrganoidPressureBudget

/- PMC10873332, Fig 1, wall shear equation IEq2 and Discussion of deposited layer · https://doi.org/10.1038/s41467-024-45710-4 -/
noncomputable def stageR (a b : ℝ) := a*b/(a+b)
theorem nonvacuous : stageR 2 2=1 := by norm_num [stageR]

end BioProblems.Statements.OrganoidPressureBudget
