import BioProblems.Statements.RecurrencePassageTime
open BioProblems.Statements.RecurrencePassageTime

namespace BioProblems.Proofs.RecurrencePassageTime

/- PMC8548820, equations (1)–(5), Type2 threshold
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8548820.1/PMC8548820.1.xml -/

theorem solution_passage (n r t K : ℝ) (hn : 0 < n) (hk : 0 < K) (hr : r ≠ 0) :
    count n r t = K ↔ t = Real.log (K/n)/r := by
  rw [count, mul_comm n, ← eq_div_iff hn.ne', eq_div_iff hr, mul_comm t]
  constructor
  · intro h
    exact Real.exp_injective (h.trans (Real.exp_log (div_pos hk hn)).symm)
  · intro h
    rw [h, Real.exp_log (div_pos hk hn)]

theorem solution_printed (n K : ℝ) (hn : 0 < n) (hk : n < K) :
    count n 2 (2*Real.log (K/n)) ≠ K := by
  rw [Ne, solution_passage _ _ _ _ hn (hn.trans hk) (by norm_num)]
  have h := Real.log_pos ((one_lt_div hn).mpr hk)
  linarith

theorem solution_nogrowth (n r t : ℝ) (hn : 0 < n) (hr : r ≤ 0) (ht : 0 ≤ t) :
    count n r t ≤ n :=
  mul_le_of_le_one_right hn.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hr ht))

end BioProblems.Proofs.RecurrencePassageTime
