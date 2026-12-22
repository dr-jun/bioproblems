import Mathlib

namespace BioProblems.Statements.DoxResponseKernel

/- PMC9004764 · Eqs. (1)–(9), Model identifiability, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9004764/ -/
noncomputable def early (g k d t : ℝ) := -g*t+(k+g)*t^2/(2*d)
noncomputable def late (g k d t : ℝ) := k*t-(k+g)*d/2
theorem nonvacuous : early 1 1 2 1 = -1/2 ∧ late 1 1 2 2 = 0 := by
  norm_num [early,late]

end BioProblems.Statements.DoxResponseKernel
