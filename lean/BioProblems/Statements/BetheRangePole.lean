import Mathlib

namespace BioProblems.Statements.BetheRangePole

/- PMC5574894, Eqs 1–12, Figs 4 and 7 · https://doi.org/10.1038/s41598-017-10554-0 -/
noncomputable def rangeKernel (v : ℝ) := v^3 / Real.log (v^2)
theorem nonvacuous : 0 < rangeKernel 2 := by
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

end BioProblems.Statements.BetheRangePole
