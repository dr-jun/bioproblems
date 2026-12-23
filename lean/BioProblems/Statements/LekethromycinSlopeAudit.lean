import Mathlib

namespace BioProblems.Statements.LekethromycinSlopeAudit

/- PMC9494998 · §4.6 Eqs 2–6, Tables 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9494998/ -/
def contains (l h x : ℝ) : Prop := l ≤ x ∧ x ≤ h
theorem nonvacuous : contains 0.05 1.04 1 ∧ ¬ contains 0.05 1.04 7.46 := by
  norm_num [contains]

end BioProblems.Statements.LekethromycinSlopeAudit
