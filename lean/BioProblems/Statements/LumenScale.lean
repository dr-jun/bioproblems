import Mathlib

namespace BioProblems.Statements.LumenScale

/- PMC12807866 · Methods, morphological features, Fig. 2, Supplementary Information (21), pp. 4–5 -/
noncomputable def printSq (p v a : ℝ) := 36*p*v/a^3
noncomputable def scaleFree (p v a : ℝ) := 36*p*v^2/a^3
theorem nonvacuous : printSq 1 8 4 ≠ printSq 1 1 1 ∧ scaleFree 1 8 4 = scaleFree 1 1 1 := by
  norm_num [printSq,scaleFree]

end BioProblems.Statements.LumenScale
