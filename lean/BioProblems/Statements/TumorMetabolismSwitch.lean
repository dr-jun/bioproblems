import Mathlib

namespace BioProblems.Statements.TumorMetabolismSwitch

/- PMC5380541 · Model equations (1)–(5), shifted Hill function and metabolic phenotypes · https://pmc.ncbi.nlm.nih.gov/articles/PMC5380541/ -/
noncomputable def hs (u t : ℝ) := (1+u*t)/(1+t)
noncomputable def rho (u v t : ℝ) := (1+u*t)/(1+v*t)

theorem nonvacuous : hs 3 1 = 2 := by norm_num [hs]

end BioProblems.Statements.TumorMetabolismSwitch
