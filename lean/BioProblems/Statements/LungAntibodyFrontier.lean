import Mathlib

namespace BioProblems.Statements.LungAntibodyFrontier

/- PMC12848809 · Methods, Basic analysis Table 3, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12848809/ -/
def gain (w q c : ℝ) := w*q-c

theorem nonvacuous : ∃ q r : ℝ, 0 < q ∧ q < r ∧ q*195661 = 12269 ∧ r*164983 = 22243 := by
  exact ⟨12269/195661,22243/164983,by norm_num⟩

end BioProblems.Statements.LungAntibodyFrontier
