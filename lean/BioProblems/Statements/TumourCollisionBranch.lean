import Mathlib

namespace BioProblems.Statements.TumourCollisionBranch

/- full_single_epsilon, scalingC_reduced_again and Sec. 6.2.1 · https://arxiv.org/abs/2609.26327 -/
def supply (c b m F : ℝ) := c*(1-m)*(b-m*F)
theorem nonvacuous : supply 1 2 0 3 = 2 := by norm_num [supply]

end BioProblems.Statements.TumourCollisionBranch
