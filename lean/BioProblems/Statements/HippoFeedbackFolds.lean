import Mathlib

namespace BioProblems.Statements.HippoFeedbackFolds

/- PMC8641876, equations (1)–(10), Figs. 2–3 and S1 Text Table C · https://pmc.ncbi.nlm.nih.gov/articles/PMC8641876/ -/
def phospho (b p : ℝ) : Prop := 0 ≤ p ∧ p^2+(2-b)*p-b=0
theorem nonvacuous : phospho (3/2) 1 := by norm_num [phospho]

end BioProblems.Statements.HippoFeedbackFolds
