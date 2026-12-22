import Mathlib

namespace BioProblems.Statements.MeclofenamateShares

/- PMC7841419 · Results fractional bioactivation, Tables 1 and 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7841419/ -/
noncomputable def share (a d : ℝ) := a/d
theorem nonvacuous : ∃ a d : ℝ, 0 < a ∧ a < d ∧ share a d = 1/2 := ⟨1,2,by norm_num [share]⟩

end BioProblems.Statements.MeclofenamateShares
