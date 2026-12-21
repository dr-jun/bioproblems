import Mathlib

namespace BioProblems.Statements.CmlCoexistenceWindow

/- PMC5497988 · §3.2.2, Table 2, Figs. 3a–c, Eqs. 4–6, 11–13 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5497988/ -/
noncomputable def coexist (t L x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ x+y=t*L ∧ x/2+y=100*L
theorem nonvacuous : coexist 150 1 100 50 := by norm_num [coexist]

end BioProblems.Statements.CmlCoexistenceWindow
