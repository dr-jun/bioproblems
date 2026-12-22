import Mathlib

namespace BioProblems.Statements.MultiarmSelectionLaw

/- PMC5792025 · Eqs. (1)–(12), Table 1 and adjusted sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC5792025/ -/
noncomputable def ratio (u v d e : ℝ) := (u/d)/(v/e)
theorem nonvacuous : ratio 1 (1/2) 2 3 = 3 ∧ (1:ℝ)/(1/2)=2 ∧ (1:ℝ)/2^2=1/4 := by
  norm_num [ratio]

end BioProblems.Statements.MultiarmSelectionLaw
