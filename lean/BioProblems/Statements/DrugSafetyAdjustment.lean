import Mathlib

namespace BioProblems.Statements.DrugSafetyAdjustment

/- PMC3540180 · Design equations [1]–[3], covariate sets, results and limitations · https://pmc.ncbi.nlm.nih.gov/articles/PMC3540180/ -/
noncomputable def mix (p a b : ℝ) := p*a+(1-p)*b
theorem nonvacuous : mix (1/2) (3/4) (1/4)=1/2 ∧ mix (3/4) 2 1-mix (1/4) 2 1=1/2 ∧
    mix (3/4) 1 2-mix (1/4) 1 2= -1/2 := by norm_num [mix]

end BioProblems.Statements.DrugSafetyAdjustment
