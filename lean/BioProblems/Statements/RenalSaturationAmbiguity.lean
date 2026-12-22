import Mathlib

namespace BioProblems.Statements.RenalSaturationAmbiguity

/- PMC7437879 · Methods, rat and porcine kidney clearance ratios, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7437879/ -/
noncomputable def rate (G V K C : ℝ) := G + V/(K+C)
theorem nonvacuous : rate 1 6 1 1 = 4 ∧ rate 1 6 1 2 = 3 ∧ (4:ℝ) < 2*3 := by
  norm_num [rate]

end BioProblems.Statements.RenalSaturationAmbiguity
