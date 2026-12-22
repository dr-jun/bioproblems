import Mathlib

namespace BioProblems.Statements.BurstTwoTimes

/- PMC11615953 · Eq 1 and the DA/(LV) rate, loading Eq 2 · https://pmc-oa-opendata.s3.amazonaws.com/PMC11615953.1/PMC11615953.1.xml -/
noncomputable def release (B x : ℝ) (n : ℕ) := B*(1-x^n)
theorem nonvacuous : release 1 (1/2) 1 = 1/2 ∧ release 1 (1/2) 2 = 3/4 := by
  norm_num [release]

end BioProblems.Statements.BurstTwoTimes
