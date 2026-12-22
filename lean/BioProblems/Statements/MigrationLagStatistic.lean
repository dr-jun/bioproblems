import Mathlib

namespace BioProblems.Statements.MigrationLagStatistic

/- PMC12848116 · Equations (1)–(5), model and mean square displacement · https://pmc.ncbi.nlm.nih.gov/articles/PMC12848116/ -/
noncomputable def eqn (a b η x dx F dF : ℝ) := (a+b)*η*dx+a*b*x-a*F-η*dF
theorem nonvacuous : eqn 2 3 4 1 0 5 (-1)=0 ∧ (1:ℝ)/2*(1+4) ≠ 4 := by
  norm_num [eqn]

end BioProblems.Statements.MigrationLagStatistic
