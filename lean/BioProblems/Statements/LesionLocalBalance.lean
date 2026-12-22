import Mathlib

namespace BioProblems.Statements.LesionLocalBalance

/- PMC10824812 · Numerical simulations, Eq. (73), Fig. 1 and FLASH discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC10824812/ -/
noncomputable def repair (n : ℝ) := 4*(1+1/(n+1))
noncomputable def convertRate (n : ℝ) := (1-1/(n+1))/10
noncomputable def pairs (n : ℝ) := n*(n-1)/2

theorem nonvacuous : repair 1 = 6 ∧ convertRate 1 = 1/20 := by
  norm_num [repair, convertRate]

end BioProblems.Statements.LesionLocalBalance
