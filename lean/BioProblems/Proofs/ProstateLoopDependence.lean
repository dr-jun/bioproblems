import BioProblems.Statements.ProstateLoopDependence

noncomputable section
namespace BioProblems.Proofs.ProstateLoopDependence
open BioProblems.Statements.ProstateLoopDependence

theorem solution_rank (x y z a b c : ℝ) (h : 0<x*y*z) (g : 0<a*b*c) :
    score x y z < score a b c ↔ a*b*c < x*y*z := by
  unfold score
  rw [← Real.log_lt_log_iff g h]
  constructor <;> intro h1 <;> linarith

theorem solution_independent (x : ℝ) :
    HasDerivAt tail (-Real.exp (-x)*x^2/2) x := by
  have h := (hasDerivAt_id' x).neg.exp.mul
    (((hasDerivAt_id' x).const_add 1).add (((hasDerivAt_id' x).pow 2).div_const 2))
  convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply,Pi.add_apply,Pi.pow_apply]; ring)

theorem solution_shared (p : ℝ) (hp : 0<p) :
    score p p p = -6*Real.log p := by
  unfold score
  rw [Real.log_mul (by positivity) hp.ne',Real.log_mul hp.ne' hp.ne']
  ring

theorem solution_false_calibration : tail 9 < Real.exp (-3) := by
  have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
  have e6 : (51:ℝ)<Real.exp 6 := by
    rw [show (6:ℝ) = (6:ℕ)* (1:ℝ) by norm_num, Real.exp_nat_mul]
    have hh : (2:ℝ)^6 < (Real.exp 1)^6 := pow_lt_pow_left₀ he (by norm_num) (by decide)
    rw [show (2:ℝ)^6=64 by norm_num] at hh
    linarith
  have h := mul_lt_mul_of_pos_left e6 (Real.exp_pos (-9))
  rw [← Real.exp_add,show (-9:ℝ)+6= -3 by norm_num] at h
  unfold tail
  linarith [Real.exp_pos (-9)]

theorem solution_dependence_bound (x y z t : ℝ) (ht : 0≤t) (h : x*y*z ≤ t^3) :
    x≤t ∨ y≤t ∨ z≤t := by
  by_contra! he
  have hx := mul_lt_mul_of_pos_right he.1 (show 0<y by linarith [he.2.1])
  have hxy : t*t<x*y := by nlinarith [he.2.1]
  have hxyz := mul_lt_mul_of_pos_right hxy (show 0<z by linarith [he.2.2])
  nlinarith [mul_le_mul_of_nonneg_left he.2.2.le (sq_nonneg t)]

end BioProblems.Proofs.ProstateLoopDependence
