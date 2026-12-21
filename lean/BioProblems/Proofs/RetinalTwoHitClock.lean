import BioProblems.Statements.RetinalTwoHitClock
open BioProblems.Statements.RetinalTwoHitClock

namespace BioProblems.Proofs.RetinalTwoHitClock

/- PMC12202645, Eqs. 1–7, Figs. 3–8 and Table 1 · https://doi.org/10.1007/s11538-025-01483-5 -/
theorem solution_upper (x : ℝ) (h : 0 ≤ x) : twoHit x ≤ x^2 := by
  unfold twoHit
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (by linarith : 0 ≤ 1+x)]

theorem solution_log_cap : Real.log 1000000 < 18 := by
  have h : 10 < Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    have k : (5:ℝ)/2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have a := pow_lt_pow_left₀ k (by norm_num : (0:ℝ) ≤ 5/2) (by decide : (3:ℕ) ≠ 0)
    exact lt_trans (by norm_num : (10:ℝ) < (5/2)^3) a
  rw [show (1000000:ℝ) = 10^(6:ℕ) by norm_num, Real.log_pow]
  have v := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<10)).mpr h
  norm_num
  linarith

theorem solution_joint_incompatibility (x u b : ℝ) (hx : 0 ≤ x)
    (hc : x ≤ 68/1000000000*Real.log 1000000)
    (h : u+b ≤ 3/100000+2*1000000*twoHit x)
    (hb : 24/1000000 ≤ b) : u < 10/1000000 := by
  have e : x ≤ 13/10000000 := by linarith [solution_log_cap]
  have e' := pow_le_pow_left₀ hx e 2
  linarith [solution_upper x hx]

theorem solution_probability_ambiguity :
    (89:ℝ)/100 = 2*(89/200) ∧ (89:ℝ)/100 ≠ 89/200 := by norm_num

end BioProblems.Proofs.RetinalTwoHitClock
