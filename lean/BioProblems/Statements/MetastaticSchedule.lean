import Mathlib

/- LinearQuadraticExp, LinearQuadraticExp1, BED, opt, two-state forward recursion and sensitivity discussion.
   https://arxiv.org/src/1312.7337 -/
namespace BioProblems.Statements.MetastaticSchedule
noncomputable section

def loadQ (s a x : ℝ) := s*x+s^2*x^2/a
def kill (a b x : ℝ) := a*x+b*x^2
theorem nonvacuous : loadQ 1 1 1 = 2 ∧ kill 1 2 1 = 3 := by norm_num [loadQ,kill]

end
end BioProblems.Statements.MetastaticSchedule
