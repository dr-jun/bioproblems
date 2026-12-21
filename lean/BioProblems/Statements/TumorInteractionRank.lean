import Mathlib

namespace BioProblems.Statements.TumorInteractionRank

/- dSdt, dRdt, substitution and structural and practical identifiability sections · https://arxiv.org/abs/2209.08402 -/
def rate (r a b x y : ℝ) := r-a*x-b*y
theorem nonvacuous : rate 1 1 1 (1/4) (1/4) = 1/2 := by norm_num [rate]

end BioProblems.Statements.TumorInteractionRank
