import Mathlib

namespace BioProblems.Statements.PeripheralCytokineSources

/- PMC10681545 · ksyn=BL·kdeg, Supplementary Information, Model Equations, tumor/skin/central IL6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10681545/ -/
noncomputable def efflux (a b x y : ℝ) := a*x+b*y
theorem nonvacuous : efflux 1 2 3 4=11 := by norm_num [efflux]

end BioProblems.Statements.PeripheralCytokineSources
