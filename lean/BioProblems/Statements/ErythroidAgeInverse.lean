import Mathlib

namespace BioProblems.Statements.ErythroidAgeInverse

/- PMC5093908, Eqs. 1–4, Differential survival in S and non-S RBCs and Figs. S1–S2 · https://doi.org/10.1002/ajh.24449 -/
noncomputable def output (r x : ℝ) := x/(x+r*(1-x))
noncomputable def threshold (r y : ℝ) := r*y/(1-y+r*y)
theorem nonvacuous : output (1/2) (1/3)=1/2 := by norm_num [output]

end BioProblems.Statements.ErythroidAgeInverse
