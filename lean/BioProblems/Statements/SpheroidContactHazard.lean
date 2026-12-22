import Mathlib

namespace BioProblems.Statements.SpheroidContactHazard

/- PMC9747056, induction, parameter sensitivity and discrepancy equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC9747056/ -/
noncomputable def induced (c q : ℝ) := 1-Real.exp (-c*q)
theorem nonvacuous : induced 1 0=0 := by simp [induced]

end BioProblems.Statements.SpheroidContactHazard
