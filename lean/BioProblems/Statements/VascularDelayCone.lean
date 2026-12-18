import Mathlib

/- xb-415–xb-418, xb-433, thm-2.1, mainth-t434 and thm-3.1
   https://arxiv.org/src/2109.05246 -/
namespace BioProblems.Statements.VascularDelayCone
noncomputable section

def rate (L x y : ℝ) := 3*L*x-2*y
theorem nonvacuous : rate (1/3) (1/10) 1 = -19/10 ∧ (0:ℝ)<1/10 := by norm_num [rate]

end
end BioProblems.Statements.VascularDelayCone
