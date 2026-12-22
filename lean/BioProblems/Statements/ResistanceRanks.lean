import Mathlib

namespace BioProblems.Statements.ResistanceRanks

/- PMC6827891 · Eqs 4–11, differential network and adaptation score · https://pmc-oa-opendata.s3.amazonaws.com/PMC6827891.1/PMC6827891.1.xml -/
noncomputable def loss (x y : ℝ) := 2*(2-x-y)^2+4*(|x|+|y|)
theorem nonvacuous : loss 0 1 = 6 ∧ loss (1/2) (1/2) = 6 := by norm_num [loss]

end BioProblems.Statements.ResistanceRanks
