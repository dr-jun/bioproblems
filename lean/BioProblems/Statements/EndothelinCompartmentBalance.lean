import Mathlib

namespace BioProblems.Statements.EndothelinCompartmentBalance

/- PMC11632605 · Eqs. (2)–(12), (17)–(23) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11632605/ -/
noncomputable def boundET (k x : ℝ) := x/(k+x)
noncomputable def pool (a b A B x : ℝ) := x+A*boundET a x+B*boundET b x
theorem nonvacuous : pool 1 1 1 1 1 = 2 ∧ boundET 1 2 = 2/3 := by
  norm_num [pool,boundET]

end BioProblems.Statements.EndothelinCompartmentBalance
