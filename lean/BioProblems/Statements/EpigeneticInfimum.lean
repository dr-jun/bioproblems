import Mathlib

namespace BioProblems.Statements.EpigeneticInfimum

/- arXiv:2401.03596 · Control system, cost, op_cont_prob, Thm_control1 and Thm_control2 · https://arxiv.org/src/2401.03596 -/
noncomputable def deficit (a : ℝ) := 1/(1+a^2)
theorem nonvacuous : deficit 0 = 1 ∧ deficit 1 = 1/2 := by norm_num [deficit]

end BioProblems.Statements.EpigeneticInfimum
