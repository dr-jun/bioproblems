import Mathlib

namespace BioProblems.Statements.PrevalentTrialScore

/- PMC5646711 · §§2–3, Eqs. (1)–(7), Theorems 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5646711/ -/
noncomputable def selected (a b x y : ℝ) := a*x/(a*x+b*y)
theorem nonvacuous : selected 1 1 2 1=2/3 ∧ selected 1 1 1 1=1/2 := by
  norm_num [selected]

end BioProblems.Statements.PrevalentTrialScore
