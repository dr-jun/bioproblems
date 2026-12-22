import Mathlib

namespace BioProblems.Statements.SpatialCompetitionBudget

/- PMC8906648 · Methods, VNHD and CT-MTD versus AT, Figs. 4–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8906648/ -/
def onNext (on : Bool) (n initial : ℕ) : Bool :=
  if on then decide (initial ≤ 2*n) else decide (initial ≤ n)
theorem nonvacuous : onNext true 2500 5000 = true ∧ onNext false 2500 5000 = false := by decide

end BioProblems.Statements.SpatialCompetitionBudget
