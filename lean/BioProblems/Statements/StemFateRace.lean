import Mathlib

namespace BioProblems.Statements.StemFateRace

/- PMC4154298, Mathematical modelling of cell-fate adoption dynamics and Supplementary Fig. S5A–E · https://doi.org/10.1242/bio.20148409 -/
noncomputable def equalRate (p d a t : ℝ) := (d+a*p*t)*Real.exp (-a*t)
theorem nonvacuous : equalRate 1 0 1 0 = 0 := by norm_num [equalRate]

end BioProblems.Statements.StemFateRace
