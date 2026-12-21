import Mathlib

namespace BioProblems.Statements.FlashOxygenYield

/- PMC12024430, reactions 1–7, Eq 8 and Figs 3–6 · https://doi.org/10.3390/antiox14040406 -/
noncomputable def used (n g : ℝ) := (53/100000)*n*(3/10)*g
theorem nonvacuous : used 20 1=159/50000 := by norm_num [used]

end BioProblems.Statements.FlashOxygenYield
