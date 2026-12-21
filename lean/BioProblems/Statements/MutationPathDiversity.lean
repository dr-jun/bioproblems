import Mathlib

namespace BioProblems.Statements.MutationPathDiversity

/- Model and successive exponential approximation, deterministic_simpson, thm:expected_simpson_additive, Special cases II and III, Appendix
   https://arxiv.org/src/2609.25838 -/

noncomputable def score (a b p q : ℝ) := (a*(1-p)+b*(1-q))/(a+b)
theorem nonvacuous : score 1 2 (1/2) (3/4) = 1/3 := by norm_num [score]

end BioProblems.Statements.MutationPathDiversity
