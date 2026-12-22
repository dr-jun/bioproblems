import BioProblems.Statements.HepaticTcpSlope

noncomputable section
namespace BioProblems.Proofs.HepaticTcpSlope
open BioProblems.Statements.HepaticTcpSlope

theorem solution_derivative (k x : ℝ) :
    HasDerivAt (logTcp k)
     (k*Real.exp (-(k*x))/(1+Real.exp (-(k*x)))^2) x := by
  have h := ((((hasDerivAt_id' x).const_mul k).neg.exp).const_add 1)
  have g : 1 + Real.exp (-(k*x)) ≠ 0 := by positivity
  convert (hasDerivAt_const x (1:ℝ)).div h g using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

theorem solution_midSlope (k : ℝ) : deriv (logTcp k) 0 = k/4 := by
  rw [(solution_derivative k 0).deriv]
  norm_num

theorem solution_printed_slope :
    deriv (logTcp (4/1.22)) 0 ≠ 1.22 := by rw [solution_midSlope]; norm_num

theorem solution_calibrate (g : ℝ) : deriv (logTcp (4*g)) 0 = g := by
  rw [solution_midSlope]; ring

theorem solution_strict (k : ℝ) (hk : 0<k) : StrictMono (logTcp k) := by
  intro x y h
  exact one_div_lt_one_div_of_lt (by positivity : 0 < 1+Real.exp (-(k*y)))
    (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left h hk))) 1)

theorem solution_inverse (k q : ℝ) (hk : 0<k) (hq : 0<q) :
    logTcp k (Real.log q / k) = q/(1+q) := by
  unfold logTcp
  rw [mul_div_cancel₀ _ hk.ne', Real.exp_neg, Real.exp_log hq]
  field_simp
  ring

end BioProblems.Proofs.HepaticTcpSlope
