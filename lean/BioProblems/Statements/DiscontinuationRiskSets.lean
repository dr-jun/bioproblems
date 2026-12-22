import Mathlib

namespace BioProblems.Statements.DiscontinuationRiskSets

/- PMC6054909 · §§2–3, Assumptions 1–3, Definition 1, Theorem 1 (13)–(17) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6054909/ -/
noncomputable def win (d a b : ℝ) := min d b-min d a
noncomputable def surv (t : ℝ) := Real.exp (-t)
theorem nonvacuous : win 3 0 1=1 ∧ surv 0=1 := by norm_num [win,surv]

end BioProblems.Statements.DiscontinuationRiskSets
