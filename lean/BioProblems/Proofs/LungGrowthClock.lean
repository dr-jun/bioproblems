import BioProblems.Statements.LungGrowthClock
open BioProblems.Statements.LungGrowthClock

namespace BioProblems.Proofs.LungGrowthClock

/- PMC9808481 · Methods (TGR, TG, inclusive CT dates), Tables 1–2, Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9808481/ -/
theorem solution_cutoff (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    growth r t ≤ 52/5 ↔ r ≤ Real.exp (t*Real.log (138/125)/3) := by
  unfold growth
  rw [← Real.log_le_log_iff hr (Real.exp_pos _),Real.log_exp]
  have e : Real.exp (3*Real.log r/t) ≤ 138/125 ↔
      3*Real.log r/t ≤ Real.log (138/125) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by norm_num : (0:ℝ)<138/125),Real.log_exp]
  rw [div_le_iff₀ ht] at e
  constructor
  · intro h
    linarith [e.mp (by linarith)]
  · intro h
    linarith [e.mpr (by linarith)]

theorem solution_sign (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    0 < growth r t ↔ 1 < r := by
  unfold growth
  rw [mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<100),sub_pos,Real.one_lt_exp_iff,
      div_pos_iff_of_pos_right ht,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<3),
      Real.log_pos_iff hr.le]

theorem solution_duration (r s t : ℝ) (hr : 1 < r) (hs : 0 < s) (hst : s < t) :
    growth r t < growth r s := by
  have h := Real.log_pos hr
  have b := div_lt_div_of_pos_left (by positivity : 0 < 3*Real.log r) hs hst
  have e := Real.exp_lt_exp.mpr b
  unfold growth
  linarith

theorem solution_dates (x y z : ℝ) :
    (y-x+1)/30.44+(z-y+1)/30.44=(z-x+1)/30.44+25/761 := by ring

theorem solution_zero : growth 0 1=0 ∧ growth 1 1=0 := by simp [growth]

end BioProblems.Proofs.LungGrowthClock
