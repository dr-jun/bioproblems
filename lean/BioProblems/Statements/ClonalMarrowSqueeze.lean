import Mathlib

namespace BioProblems.Statements.ClonalMarrowSqueeze

/- arXiv 2401.05316, section 2 system (2), (*), (**), stability theorem and Global Stability remark · https://arxiv.org/abs/2401.05316 -/
noncomputable def response (r k y : ℝ) := max 0 (r-k*y)
theorem nonvacuous : response 2 (1/2) 2 = 1 ∧ response 3 1 1 = 2 ∧
    (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num [response]

end BioProblems.Statements.ClonalMarrowSqueeze
