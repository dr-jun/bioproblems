import Mathlib

namespace BioProblems.Statements.ParpSelectivityMargin

/- PMC13169362 · Eqs. 7–10 and Results and Discussion, four inhibitors · https://pmc.ncbi.nlm.nih.gov/articles/PMC13169362/ -/
noncomputable def gap (k a b : ℝ) := k * Real.log a - k * Real.log b
theorem nonvacuous : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ gap 1 a b = 0 :=
  ⟨1,1,by norm_num [gap]⟩

end BioProblems.Statements.ParpSelectivityMargin
