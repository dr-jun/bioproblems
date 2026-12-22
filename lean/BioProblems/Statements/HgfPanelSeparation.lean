import Mathlib

namespace BioProblems.Statements.HgfPanelSeparation

/- PMC4427303 · S6 Table, model selection and likelihood ratio test in Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC4427303/ -/
def distinguishes (a b c d e f g h : ℕ) : Prop :=
  1 ≤ b ∧ 1 ≤ a+d ∧ 1 ≤ f+g+e ∧ 1 ≤ a+c+e ∧ 1 ≤ g+h+d ∧ 1 ≤ f+a+c ∧ 1 ≤ f+d+e
theorem nonvacuous : distinguishes 1 1 0 1 1 0 0 0 := by norm_num [distinguishes]

end BioProblems.Statements.HgfPanelSeparation
