import Mathlib

namespace BioProblems.Statements.BladderPassageMixture

/- PMC4108884 · Eqs. 1–7 and first passage from state 0 to state 2, Figs. 5–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4108884/ -/
noncomputable def mass (a b c : ℝ) := a*b+c
theorem nonvacuous : mass 0.3967742 0.03252033 0.02507837 = 0.037981597919486 := by
  norm_num [mass]

end BioProblems.Statements.BladderPassageMixture
