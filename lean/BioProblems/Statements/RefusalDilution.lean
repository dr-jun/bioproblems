import Mathlib

namespace BioProblems.Statements.RefusalDilution

/- PMC5000409 · Table 1, Analysis methods, Simulation procedure, Discussion of 2SPS/2SRI · https://pmc.ncbi.nlm.nih.gov/articles/PMC5000409/ -/
noncomputable def uptake (p q : ℝ) := (1-p)*(1-q)
theorem nonvacuous : uptake (1/4) 0 = 3/4 ∧ (3:ℝ)/4/(1/4)=3 ∧ (3:ℝ)/4/(1-1/4)=1 := by
  norm_num [uptake]

end BioProblems.Statements.RefusalDilution
