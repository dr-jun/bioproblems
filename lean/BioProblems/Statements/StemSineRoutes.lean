import Mathlib

namespace BioProblems.Statements.StemSineRoutes

/- PMC8590129 · Eq. 1 and Figs. 1–10, discussion and conclusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8590129/ -/
noncomputable def step (r x : ℝ) := x + r*Real.sin x
theorem nonvacuous : ∃ r x : ℝ, r > 0 ∧ step r x ≠ x := by
  exact ⟨1,Real.pi/2,by simp [step]⟩

end BioProblems.Statements.StemSineRoutes
