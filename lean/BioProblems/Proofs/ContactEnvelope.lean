import BioProblems.Statements.ContactEnvelope
open BioProblems.Statements.ContactEnvelope

namespace BioProblems.Proofs.ContactEnvelope

/- PMC8137148, Fig. 1 supplement 5, Fig. 6 and Methods on biochemical competition, n=3 · https://doi.org/10.7554/eLife.61011 -/
theorem solution_reversal :
    risk (1/8) (1/10) < 1/10*risk (1/8) 1 ∧
    4/5*risk (1/8) 1 < risk (1/8) (4/5) := by norm_num [risk]

theorem solution_upper_support (x q a : ℝ) (hx : 0 ≤ x) (hq : 0 < q)
    (ha : 0 < a) (h : q^3 = 2*a) :
    risk a x ≤ x/q * risk a q := by
  unfold risk
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hx (sq_nonneg (x-q)))
    (show 0 ≤ q*(2*x+q) by positivity),congrArg (fun z => z*(x^3-x*q^2)) h,
    mul_nonneg (mul_nonneg hx (sq_nonneg (x-q)))
      (show 0 ≤ q^2*(2*x+q) by positivity)]

theorem solution_lower_contact (x a : ℝ) (hx : 0 < x) (hu : x < 1) (ha : 0 < a)
    (h : a*(2*x+1)=x^2*(x^2+2*x+3)) :
    risk a x+(1-x)*(3*a*x^2/(a+x^3)^2) = risk a 1 := by
  unfold risk
  field_simp
  have _ := hu
  linear_combination -a*(1-x)^2*h

end BioProblems.Proofs.ContactEnvelope
