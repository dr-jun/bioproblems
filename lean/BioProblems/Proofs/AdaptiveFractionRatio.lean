import BioProblems.Statements.AdaptiveFractionRatio

noncomputable section
namespace BioProblems.Proofs.AdaptiveFractionRatio
open BioProblems.Statements.AdaptiveFractionRatio

theorem solution_swap (a b l h : ℝ) (ha : 0 ≤ a) (hab : a < b) (hl : 0 ≤ l) (hh : l < h) :
    dose a h+dose b l < dose a l+dose b h := by
  have hb : 0 < b := ha.trans_lt hab
  have hp : 0 < h := hl.trans_lt hh
  have E : dose a l+dose b h-(dose a h+dose b l)=(b-a)*(h-l)*(3+(a+b)*(h+l)) := by
    unfold dose
    ring
  apply sub_pos.mp
  rw [E]
  exact mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hh)) (by positivity)
theorem solution_pair_gain (x y : ℝ) :
    dose 1 (x+y)+dose 1 (x-y)-2*dose 1 x=2*y^2 := by unfold dose; ring
theorem solution_constant_anatomy (a x y : ℝ) :
    dose a x*(dose 1 (x+y)+dose 1 (x-y))-dose 1 x*(dose a (x+y)+dose a (x-y))=
      6*a*x*y^2*(1-a) := by unfold dose; ring
theorem solution_loss_example :
    (dose (1/5) (3/2)+dose (4/5) (9/2))*(2*dose 1 3) >
    (dose (1/5) 3+dose (4/5) 3)*(dose 1 (3/2)+dose 1 (9/2)) := by norm_num [dose]

end BioProblems.Proofs.AdaptiveFractionRatio
