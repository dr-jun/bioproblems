import BioProblems.Statements.BreastDelayedLqr

open BioProblems.Statements.BreastDelayedLqr

/- Eqs. (1), (3)–(8), (20)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4551285.1/PMC4551285.1.xml -/
namespace BioProblems.Proofs.BreastDelayedLqr
noncomputable section

theorem solution_stationary (r b p x y : ℝ) (h : r*x+b*p=0) :
    cost r b p y-cost r b p x = r*(y-x)^2/2 := by
  unfold cost
  linear_combination (y-x)*h
theorem solution_strict (r b p x y : ℝ) (h : r*x+b*p=0) (hr : 0 < r) (ne : y ≠ x) :
    cost r b p x < cost r b p y := by
  apply sub_pos.mp
  rw [solution_stationary r b p x y h]
  exact div_pos (mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) (by norm_num)
theorem solution_input (b p r : ℝ) (hr : 0 < r) : r*(-b*p/r)+b*p=0 := by
  field_simp
  ring
theorem solution_shift (a b p q x y : ℝ) :
    p*(a*x+b*y)+q*a*y = (a*p)*x+(a*q+b*p)*y := by ring

end
end BioProblems.Proofs.BreastDelayedLqr
