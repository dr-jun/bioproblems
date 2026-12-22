import Mathlib

namespace BioProblems.Statements.ReleaseHalfLifeContrast

/- PMC7673712 · Table 1, results on cation and anion contrasts, Half-life determination studies · https://pmc.ncbi.nlm.nih.gov/articles/PMC7673712/ -/
def panel (x : ℝ) : Prop :=
  x = 289 ∨ x = 242 ∨ x = 325 ∨ x = 243 ∨ x = 211 ∨ x = 324 ∨
  x = 959 ∨ x = 996 ∨ x = 1061 ∨ x = 21/5

theorem nonvacuous : panel (21/5) ∧ panel 1061 ∧ panel 289 ∧ panel 211 := by
  norm_num [panel]

end BioProblems.Statements.ReleaseHalfLifeContrast
