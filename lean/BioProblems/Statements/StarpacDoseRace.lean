import Mathlib

namespace BioProblems.Statements.StarpacDoseRace

/- PMC6595589 · The STARPAC design and rules, Fig. 1, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6595589/ -/
def stopped (a b c d e : ℕ) := 6 ≤ a ∨ 6 ≤ b ∨ 6 ≤ c ∨ 6 ≤ d ∨ 6 ≤ e ∨
  24 ≤ a+b+c+d+e

theorem nonvacuous : ¬ stopped 4 5 4 5 5 ∧ stopped 4 5 5 5 5 := by unfold stopped; omega

end BioProblems.Statements.StarpacDoseRace
