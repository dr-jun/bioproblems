import Mathlib

namespace BioProblems.Statements.EpoetinTransitTracking

/- PMC7577019 · PK and PD models, Eqs. 1–8 and Bayesian fit · https://pmc.ncbi.nlm.nih.gov/articles/PMC7577019/ -/
noncomputable def drive (s k c : ℝ) : ℝ := s*c/(k+c)
theorem nonvacuous : ∃ s k c : ℝ, 0 < s ∧ 0 < k ∧ 0 < c ∧ drive s k c = 1 := by
  exact ⟨2,1,1,by norm_num [drive]⟩

end BioProblems.Statements.EpoetinTransitTracking
