import Mathlib

namespace BioProblems.Statements.PhenotypeVarianceBalance

/- PMC11885588, population balance derivation and E, H, M subpopulation integrals · https://doi.org/10.1038/s41540-025-00502-4 -/
noncomputable def variance (p x y : ℝ) := p*(1-p)*(x-y)^2
theorem nonvacuous : variance (1/2) 1 0 = 1/4 := by norm_num [variance]

end BioProblems.Statements.PhenotypeVarianceBalance
