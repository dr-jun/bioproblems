import Mathlib

namespace BioProblems.Statements.TwoMinutePooling

/- PMC10002929 · §2, §3, Fig. 1, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10002929/ -/
noncomputable def loss (a b : ℝ) := 7*(a-6/7)^2+3*(b-2/3)^2
theorem nonvacuous : ∃ a b : ℝ, 2/7 ≤ a ∧ a ≤ b ∧ b ≤ 1 := ⟨4/5,4/5,by norm_num⟩

end BioProblems.Statements.TwoMinutePooling
