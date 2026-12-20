import Mathlib

namespace BioProblems.Statements.RecurrencePassageTime

/- PMC8548820, equations (1)–(5), Type2 threshold
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8548820.1/PMC8548820.1.xml -/

noncomputable def count (n r t : ℝ) := n * Real.exp (r*t)

theorem nonvacuous : count 2000 2 (Real.log (10^9/2000)/2) = 10^9 := by
  rw [count, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log (by norm_num)]
  norm_num

end BioProblems.Statements.RecurrencePassageTime
