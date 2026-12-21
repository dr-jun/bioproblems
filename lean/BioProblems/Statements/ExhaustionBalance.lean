import Mathlib

namespace BioProblems.Statements.ExhaustionBalance

/- PMC13541251, Eqs 1–9 and spatial response analysis · https://doi.org/10.1371/journal.pcbi.1014690 -/
noncomputable def burden (x a k j : ℝ) := x*a/(1+k*x*j)
theorem nonvacuous : burden 1 2 1 1=1 := by norm_num [burden]

end BioProblems.Statements.ExhaustionBalance
