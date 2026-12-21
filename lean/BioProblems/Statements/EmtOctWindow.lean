import Mathlib

namespace BioProblems.Statements.EmtOctWindow

/- PMC4694822 · Fig. 2 and stemness window, Supplementary Materials model formulation Eqs. 1–6 and OCT4 activation · https://pmc.ncbi.nlm.nih.gov/articles/PMC4694822/ -/
/-- LIN28 in thousands of molecules, OCT4 normalized. -/
noncomputable def response (x : ℝ) := x^2 / (480^2+x^2)

theorem nonvacuous : ∃ x : ℝ, 0 < x ∧ 1/4 < response x ∧ response x < 13/20 := by
  exact ⟨480, by norm_num [response]⟩

end BioProblems.Statements.EmtOctWindow
