import Mathlib

namespace BioProblems.Statements.AutophagyScheduleBounds

/- PMC6363771 · Eqs. 1a–f, 2–6, Figs. 3–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6363771/ -/
noncomputable def cost (t δ w area : ℝ) := t*w+δ*area
theorem nonvacuous : ∃ t δ w area : ℝ, 0 < w ∧ 0 < area ∧ cost t δ w area = 3 := by
  exact ⟨1,1,1,2,by norm_num [cost]⟩

end BioProblems.Statements.AutophagyScheduleBounds
