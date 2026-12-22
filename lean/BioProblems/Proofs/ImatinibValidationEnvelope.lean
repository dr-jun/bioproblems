import BioProblems.Statements.ImatinibValidationEnvelope

noncomputable section
namespace BioProblems.Proofs.ImatinibValidationEnvelope
open BioProblems.Statements.ImatinibValidationEnvelope

theorem solution_rounding (b a f g m : ℝ)
    (h : 37 ≤ m) (ha : |a-m| ≤ 1/2) : ¬ acceptable b a f g := by
  intro e
  linarith [(abs_le.mp ha).1,e.2.1]

theorem solution_allometry (x c v : ℝ) (hx : 0 < x) (hv : 0 < v) :
    c*x^3/(v*x^4) = c/v/x := by field_simp

theorem solution_subgroup (p a b c d : ℝ) (hp : 0 < p) (hu : p < 1)
    (h : p*a+(1-p)*b < p*c+(1-p)*d) (ha : c ≤ a) : b < d := by
  by_contra! e
  linarith [mul_le_mul_of_nonneg_left ha hp.le,
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hu.le)]

theorem solution_ranking :
    (1:ℝ)^2+1^2 < 0^2+3^2 ∧ (1:ℝ)/1+1/10 > 0/1+3/10 ∧
    (1:ℝ)/2*4+1/2*0 < 1/2*1+1/2*4 ∧ (4:ℝ)>1 := by norm_num

end BioProblems.Proofs.ImatinibValidationEnvelope
