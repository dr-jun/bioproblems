import Mathlib

namespace BioProblems.Statements.EstrogenBalanceGeometry

/- PMC3573949 · Equilibrium constants and Eqs. 1–24, Figs. 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3573949/ -/
noncomputable def level (v d₁ d₂ k : ℝ) := k*v/(d₁*d₂)
theorem nonvacuous : ∃ v d₁ d₂ k : ℝ, 0 < v ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < k ∧ level v d₁ d₂ k = 1 := by
  exact ⟨1,1,1,1,by norm_num [level]⟩

end BioProblems.Statements.EstrogenBalanceGeometry
