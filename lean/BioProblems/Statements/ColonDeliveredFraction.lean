import Mathlib

namespace BioProblems.Statements.ColonDeliveredFraction

/- PMC9628061 · Methods, Study procedures, Overall survival with dose intensity, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9628061/ -/
noncomputable def combined (bolus infusion : ℝ) := (400*bolus+2400*infusion)/2800
theorem nonvacuous : combined 0 1 = 6/7 := by norm_num [combined]

end BioProblems.Statements.ColonDeliveredFraction
