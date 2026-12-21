import Mathlib

namespace BioProblems.Statements.StemConstraintEntropy

/- Entropy Estimation, eq.entropy and both differentiation series · https://arxiv.org/abs/1712.07870 -/
noncomputable def binH (p : ℝ) := -p * Real.log p - (1-p)*Real.log (1-p)
theorem nonvacuous : binH 0 = 0 ∧ binH 1 = 0 := by norm_num [binH]

end BioProblems.Statements.StemConstraintEntropy
