import Mathlib

namespace BioProblems.Statements.WoundRheologySeparation

/- PMC6279375 · Fig. 8, Fig. S5G, mechanical model (1)–(2) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6279375/ -/
noncomputable def relax (a k t : ℝ) := a*(1-Real.exp (-(t/k)))
theorem nonvacuous : relax 2 1 (Real.log 2)=1 := by
  norm_num [relax,Real.exp_neg,Real.exp_log]

end BioProblems.Statements.WoundRheologySeparation
