import Mathlib

namespace BioProblems.Statements.PancreaticPlatformRule

/- PMC8722115 · Bayesian decision (1), allocation and Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8722115/ -/
noncomputable def graduate (n d q : ℝ) : Prop := n/d > q
noncomputable def ctrlProb (m : ℝ) := 1/(1+3*m)
theorem nonvacuous : ctrlProb 3 = 1/10 ∧ graduate 68 100 (67/100) ∧ ¬graduate 67 100 (67/100) := by
  norm_num [ctrlProb, graduate]

end BioProblems.Statements.PancreaticPlatformRule
