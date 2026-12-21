import Mathlib

namespace BioProblems.Statements.BreastSurvivalOrientation

/- PMC8271219 · Population dynamics model formulation and Fig. 5A–F · https://pmc.ncbi.nlm.nih.gov/articles/PMC8271219/ -/
noncomputable def printed (c x : ℝ) := Real.exp x / (Real.exp x+c)
noncomputable def death (c x : ℝ) := c / (Real.exp x+c)

theorem nonvacuous : ∃ c x : ℝ, 0 < c ∧ -6 ≤ x ∧ x ≤ 6 ∧ printed c x = 5/8 := by
  exact ⟨3/5,0,by norm_num [printed]⟩

end BioProblems.Statements.BreastSurvivalOrientation
