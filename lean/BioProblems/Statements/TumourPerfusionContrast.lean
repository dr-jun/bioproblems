import Mathlib

namespace BioProblems.Statements.TumourPerfusionContrast

/- PMC11970947 · Eqs. (2)–(7), Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11970947/ -/
noncomputable def area (r : ℝ) := r/(1+r)
theorem nonvacuous : area 1=1/2 := by norm_num [area]

end BioProblems.Statements.TumourPerfusionContrast
