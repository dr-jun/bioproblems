import Mathlib

namespace BioProblems.Statements.MelanomaInteraction

/- PMC10496669, E1–E4 and the core and extended networks · https://doi.org/10.1136/jitc-2023-006766 -/
noncomputable def shifted (x l : ℝ) := (1+l*x)/(1+x)
theorem nonvacuous : shifted 1 3 = 2 ∧ shifted 1 (1/2) = 3/4 := by norm_num [shifted]

end BioProblems.Statements.MelanomaInteraction
