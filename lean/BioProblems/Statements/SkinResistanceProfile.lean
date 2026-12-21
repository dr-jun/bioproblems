import Mathlib

namespace BioProblems.Statements.SkinResistanceProfile

/- PMC5368607, Eqs 1–5, Figs 6–7 and Table 2 · https://doi.org/10.1038/srep45292 -/
noncomputable def R (g d : ℝ) := Real.exp g / d
theorem nonvacuous : R 0 1 = 1 := by norm_num [R]

end BioProblems.Statements.SkinResistanceProfile
