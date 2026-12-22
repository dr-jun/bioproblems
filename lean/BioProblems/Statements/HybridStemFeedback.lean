import Mathlib

namespace BioProblems.Statements.HybridStemFeedback

/- PMC7794989 · Fig. 1–2, Methods Eqs. (1)–(5), coupled and uncoupled EMP networks · https://pmc.ncbi.nlm.nih.gov/articles/PMC7794989/ -/
noncomputable def toggle (x : ℝ) := (26+x^2)/(7*(1+x^2))
theorem nonvacuous : toggle 3 = 1/2 ∧ toggle (1/2) = 3 := by norm_num [toggle]

end BioProblems.Statements.HybridStemFeedback
