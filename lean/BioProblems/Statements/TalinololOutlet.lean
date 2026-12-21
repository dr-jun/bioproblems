import Mathlib

namespace BioProblems.Statements.TalinololOutlet

/- PMC12932482 · Transport clearance Eqs. 1–4, Figs. 5–6, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC12932482/ -/
noncomputable def flux (v k b c : ℝ) := v*c/(k+b)
theorem nonvacuous : ∃ v k b c : ℝ, 0 < v ∧ 0 < k ∧ 0 ≤ b ∧ 0 ≤ c ∧ v < flux v k b c := by
  exact ⟨1,1,0,2,by norm_num [flux]⟩

end BioProblems.Statements.TalinololOutlet
