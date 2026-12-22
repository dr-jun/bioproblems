import Mathlib

namespace BioProblems.Statements.HepaticRatePenalty

/- PMC5995845 · Methods, Eqs. 1–2, Fig. 2a · https://pmc.ncbi.nlm.nih.gov/articles/PMC5995845/ -/
noncomputable def objective (D l r : ℝ) := D+l*r
theorem nonvacuous : objective 3 1 2 = objective 5 1 0 ∧
    objective 3 2 2 > objective 5 2 0 := by norm_num [objective]

end BioProblems.Statements.HepaticRatePenalty
