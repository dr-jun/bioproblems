import Mathlib

namespace BioProblems.Statements.PediatricRatios

/- PMC13270446 · Equation (1), Table 3, Supporting Information Tables S6–S7 -/
noncomputable def loss (x y r : ℝ) := max |r*x-1| |r*y-1|
theorem nonvacuous : loss 1 3 (1/2) = 1/2 := by norm_num [loss]

end BioProblems.Statements.PediatricRatios
