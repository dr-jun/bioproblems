import Mathlib

/- BEAM equations, foldbif, Appendix B, relapse and immune persistence sections
   https://arxiv.org/src/2608.17955 -/
namespace BioProblems.Statements.BlastMemoryFold
noncomputable section

def gap (H b : ℝ) := H^2-2*H*b-b^2
def eqn (H d b : ℝ) := b^2-(H-d)*b+d*H
theorem nonvacuous : eqn (7/10) (1/10) (3/10 - Real.sqrt 2/10) = 0 := by
 unfold eqn
 nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end
end BioProblems.Statements.BlastMemoryFold
