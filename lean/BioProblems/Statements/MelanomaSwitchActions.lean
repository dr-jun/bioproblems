import Mathlib

namespace BioProblems.Statements.MelanomaSwitchActions

/- PMC9678737 · Fig. 1C–F, STAR Methods Eqs. 1–3, transition action and probability · https://pmc.ncbi.nlm.nih.gov/articles/PMC9678737/ -/
noncomputable def weight (a : ℝ) := Real.exp (-a)
theorem nonvacuous : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ weight b < weight a := by
  exact ⟨0,1,by simp [weight]⟩

end BioProblems.Statements.MelanomaSwitchActions
