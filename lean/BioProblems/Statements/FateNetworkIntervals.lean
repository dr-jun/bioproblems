import Mathlib

namespace BioProblems.Statements.FateNetworkIntervals

/- PMC12364581, theorem 2.1, steady-state prevalence and §4.5, (4.11) and T3–T6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12364581/ -/
def monoSquare (u v w z : Set ℕ) : Prop :=
  v ⊆ u ∧ w ⊆ u ∧ z ⊆ v ∧ z ⊆ w
theorem nonvacuous : monoSquare {0,1} {0} {1} ∅ := by
  simp [monoSquare]

end BioProblems.Statements.FateNetworkIntervals
