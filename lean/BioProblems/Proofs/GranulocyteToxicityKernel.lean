import BioProblems.Statements.GranulocyteToxicityKernel

open BioProblems.Statements.GranulocyteToxicityKernel

/- Equa–Equk and scenarios for G-CSF timing
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4302124.1/PMC4302124.1.xml -/
namespace BioProblems.Proofs.GranulocyteToxicityKernel
noncomputable section

theorem solution_derivative (k t : ℝ) :
    HasDerivAt (density k) (kernelSlope k t) t := by
  have h := (((((hasDerivAt_id' t).pow 3).const_mul (k^4)).mul
    (((hasDerivAt_id' t).const_mul (-k)).exp)).div_const 6)
  unfold kernelSlope density
  convert h using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)

private theorem negProd {a b : ℝ} (h : 0<a) : a*b<0 ↔ b<0 := by
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ h : a*b<a*0 ↔ b<0)

theorem solution_peak (k t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    (0 < kernelSlope k t ↔ t < 3/k) ∧ (kernelSlope k t = 0 ↔ t = 3/k) ∧
      (kernelSlope k t < 0 ↔ 3/k < t) := by
  have hp : 0 < k^4*t^2*Real.exp (-k*t)/6 := by positivity
  have hr : kernelSlope k t = k^4*t^2*Real.exp (-k*t)/6 * (3-k*t) := by unfold kernelSlope; ring
  rw [hr, mul_pos_iff_of_pos_left hp, negProd hp,
    mul_eq_zero, or_iff_right hp.ne', lt_div_iff₀ hk, eq_div_iff hk.ne', div_lt_iff₀ hk]
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

theorem solution_balance (u k a b c d : ℝ) :
    u-k*a+(k*a-k*b)+(k*b-k*c)+(k*c-k*d)=u-k*d := by ring

theorem solution_independent_sink (k a b c d : ℝ) :
    (0-k*a+(k*a-k*b)+(k*b-k*c)+(k*c-k*d) = -k*d) ∧
    (0:ℝ)-1*1 ≠ 0-1*0 := by exact ⟨by ring,by norm_num⟩

theorem solution_first_cycle (x y f K : ℝ) :
    (f*K*x+K*y) - f*K*(x+y) = -(f-1)*K*y := by ring

end
end BioProblems.Proofs.GranulocyteToxicityKernel
