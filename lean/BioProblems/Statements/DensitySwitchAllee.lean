import Mathlib

namespace BioProblems.Statements.DensitySwitchAllee

/- PMC4559422 · Eqs. (1)–(6), Fig. 2 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4559422/ -/
noncomputable def rest (k t x : ℝ) := 1/(1+Real.exp (2*k*(t-x)))
noncomputable def net (k t x : ℝ) := rest k t x * (1-x)
theorem nonvacuous : net 100 (999/1000) (999/1000) = 1/2000 := by
  norm_num [net,rest]

end BioProblems.Statements.DensitySwitchAllee
