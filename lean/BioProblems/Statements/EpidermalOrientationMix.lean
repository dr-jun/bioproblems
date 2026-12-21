import Mathlib

namespace BioProblems.Statements.EpidermalOrientationMix

/- PMC13381794 · Eqs. 1–13 and Figs. 2, 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13381794/ -/
noncomputable def early (a b c : ℝ) := (4*a+5*b+11*c)/20
noncomputable def late (a b c : ℝ) := (12*a+5*b+3*c)/20
theorem nonvacuous : ∃ a b c : ℝ, 0 ≤ c ∧ c < b ∧ b < a ∧ early a b c < late a b c := by
  exact ⟨2,1,0, by norm_num [early,late]⟩

end BioProblems.Statements.EpidermalOrientationMix
