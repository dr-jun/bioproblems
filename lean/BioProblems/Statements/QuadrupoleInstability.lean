import Mathlib

/- (1.1)–(1.5), result1, result2, principle, 8 eigenvalues and d eigenvalue
   https://arxiv.org/src/2601.15647 -/
namespace BioProblems.Statements.QuadrupoleInstability
noncomputable section

def modeSlope (a : ℝ) := (a/2, -3*a/2)
theorem nonvacuous : modeSlope (-2) = (-1,3) := by norm_num [modeSlope]

end
end BioProblems.Statements.QuadrupoleInstability
