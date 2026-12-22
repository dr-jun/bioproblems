import Mathlib

namespace BioProblems.Statements.EpithelialDivisionCutoff

/- arXiv:1112.0465 · Single cell analysis, master equation, Fig. 4E–F, growth model and Fig. 5 · https://arxiv.org/abs/1112.0465 -/
noncomputable def hill (a h r : ℝ) := r*a^4/(a^4+h^4)
noncomputable def pointRate (a h r : ℝ) := max (r*(a-h)) 0
theorem nonvacuous : hill 85 170 1 = 1/17 ∧ pointRate 85 170 1 = 0 := by
  norm_num [hill,pointRate]

end BioProblems.Statements.EpithelialDivisionCutoff
