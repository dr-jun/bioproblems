import Mathlib

namespace BioProblems.Statements.MutationClockAudit

/- PMC10266611, (1)–(20), low-dose comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10266611.1/PMC10266611.1.xml -/

noncomputable def weights (x y : ℝ) (k : ℕ) := (x ^ k / k.factorial) * Real.exp (-y)

noncomputable def tailRisk (n : ℕ) (x : ℝ) := 1 - Real.exp (-x) *
  ∑ k ∈ Finset.range (n+1), x^k / (k.factorial : ℝ)

theorem nonvacuous : tailRisk 0 0 = 0 ∧ weights 0 0 0 = 1 := by
  simp [tailRisk, weights]

end BioProblems.Statements.MutationClockAudit
