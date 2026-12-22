import BioProblems.Statements.FlashChamberBalance

noncomputable section
namespace BioProblems.Proofs.FlashChamberBalance
open BioProblems.Statements.FlashChamberBalance

theorem solution_integral (d v c : ℝ) (hd : 0<d) :
    (∫ x in (0:ℝ)..d, field x d v c) = v := by
  unfold field
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  ring
theorem solution_boundary (d v c : ℝ) (hd : 0<d) : 0 ≤ field 0 d v c ↔ c*d^2≤2*v := by
  rw [field,zero_sub,mul_neg,← sub_eq_add_neg,sub_nonneg,le_div_iff₀ hd]
  constructor <;> intro h <;> linarith
theorem solution_charge (n t e w x a b : ℝ) (hn : 0<n) (ht : 0<t) (he : 0<e)
    (hw : 0<w) (hb : 0<b) :
    (a*e*n*t*x)/(b*e*n*t*w)=a/b*(x/w) := by field_simp
theorem solution_half : (3.92:ℝ)*(1/2)=1.96 := by norm_num

end BioProblems.Proofs.FlashChamberBalance
