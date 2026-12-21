import Mathlib

namespace BioProblems.Statements.GompertzObserverMass

/- PMC8687374 · Sections 2–4, Eqs. 2–11, 14–19, 24–26 and simulation · https://pmc.ncbi.nlm.nih.gov/articles/PMC8687374/ -/
noncomputable def mass (s v : ℝ) := s^2*v^2/28
theorem nonvacuous : ∃ s v : ℝ, 0 < s ∧ 0 < v ∧ mass s v < 1 := by
  exact ⟨1,1,by norm_num [mass]⟩

end BioProblems.Statements.GompertzObserverMass
