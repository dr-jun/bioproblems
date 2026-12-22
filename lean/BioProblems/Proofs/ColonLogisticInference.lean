import BioProblems.Statements.ColonLogisticInference

noncomputable section
namespace BioProblems.Proofs.ColonLogisticInference
open BioProblems.Statements.ColonLogisticInference

theorem solution_derivative {a : ℝ} (ha : 0 < a) (k t : ℝ) :
    HasDerivAt (curve a k) (k*curve a k t*(1-curve a k t)) t := by
  have hd : 0 < 1+a*Real.exp (-(k*t)) := by positivity
  have hv := ((((hasDerivAt_id' t).const_mul k).neg.exp.const_mul a).const_add 1).inv hd.ne'
  unfold curve
  simp only [one_div]
  convert hv using 1
  all_goals try rfl
  all_goals simp only [Pi.neg_apply]
  all_goals try field_simp
  all_goals ring

theorem solution_same_trajectory (a k t : ℝ) :
    rate a k t*(1-curve a k t) = k*curve a k t*(1-curve a k t) := by
  simp [rate,curve,div_eq_mul_inv]

theorem solution_correct_midpoint {a k : ℝ} (ha : 0 < a) (hk : k ≠ 0) (t : ℝ) :
    curve a k t = 1/2 ↔ t = Real.log a / k := by
  unfold curve
  rw [Real.exp_neg, ← div_eq_mul_inv]
  have hp : 0 < 1+a/Real.exp (k*t) := by positivity
  rw [div_eq_div_iff hp.ne' (by norm_num : (2:ℝ) ≠ 0),eq_div_iff hk]
  constructor
  · intro h
    have he := (div_eq_one_iff_eq (Real.exp_pos (k*t)).ne').mp
      (show a/Real.exp (k*t)=1 by linarith)
    rw [he,Real.log_exp,mul_comm]
  · intro h
    rw [mul_comm k t,h,Real.exp_log ha,div_self ha.ne']
    norm_num

theorem solution_table :
    curve 3335 (11/100) 68 ≠ 1/2 ∧ 68 < Real.log 3335 / (11/100) := by
  have h : Real.exp 8 < (11/4:ℝ)^8 := by
    rw [show (8:ℝ)=(8:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by decide)
  have hh : (68:ℝ) < Real.log 3335 / (11/100) := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<11/100),Real.lt_log_iff_exp_lt (by norm_num)]
    exact (Real.exp_lt_exp.mpr (by norm_num : (68:ℝ)*(11/100)<8)).trans (by linarith)
  exact ⟨fun he => hh.ne ((solution_correct_midpoint (by norm_num) (by norm_num) _).mp he),hh⟩

theorem solution_unrestricted_alpha : curve 0 1 0 = curve 0 1 1 ∧
    (1+(-1:ℝ)*Real.exp (-(1*0))) = 0 := by norm_num [curve]

end BioProblems.Proofs.ColonLogisticInference
