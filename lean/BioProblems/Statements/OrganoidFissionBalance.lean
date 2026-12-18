import Mathlib

namespace BioProblems.Statements.OrganoidFissionBalance

noncomputable section

/- PMC8419000, FD4–5. Binary uniform fission only. Event density γN=y² on [0,1], zero beyond. -/
/-- For 0 < x ≤ 1, q < x would require parent x/q > 1. -/
def innerGain (x : ℝ) := ∫ q in x..1, (x/q)^2
def rawGain (s : ℝ) := ∫ x in s..1, innerGain x
def netGain (s : ℝ) := (∫ y in s..1, 2*y) - s^2

theorem nonvacuous : rawGain 1 = 0 ∧ netGain 1 = -1 := by
  simp [rawGain, netGain]

end

end BioProblems.Statements.OrganoidFissionBalance
