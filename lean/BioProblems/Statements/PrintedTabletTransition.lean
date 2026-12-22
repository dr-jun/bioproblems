import Mathlib

namespace BioProblems.Statements.PrintedTabletTransition

/- PMC12349063 · §3.4, Eq. (1), Table 6, Fig. 11, response surfaces · https://pmc.ncbi.nlm.nih.gov/articles/PMC12349063/ -/
theorem nonvacuous : ∃ a b m : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧ b > a ∧ m < 1 :=
  ⟨452/1000,662/1000,388/1000,by norm_num⟩

end BioProblems.Statements.PrintedTabletTransition
