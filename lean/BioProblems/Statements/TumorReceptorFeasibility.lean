import Mathlib

namespace BioProblems.Statements.TumorReceptorFeasibility

/- PMC10628546 · Microenvironment Eqs. (7)–(9), Neumann boundary and receptor binding · https://pmc.ncbi.nlm.nih.gov/articles/PMC10628546/ -/
noncomputable def advanceDrug (a b p g t d w u : ℝ) :=
  (1-t*(4*a+p+g))*d + t*a*w + t*(p*b-u)
theorem nonvacuous : advanceDrug 1 2 0 1 (1/10) 0 0 1 = -1/10 := by
  norm_num [advanceDrug]

end BioProblems.Statements.TumorReceptorFeasibility
