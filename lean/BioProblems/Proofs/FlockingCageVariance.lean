import BioProblems.Statements.FlockingCageVariance
open BioProblems.Statements.FlockingCageVariance

namespace BioProblems.Proofs.FlockingCageVariance

/- arXiv:1706.01113v1 · Model, phase diagram, Mean square displacement in the solid phases · https://arxiv.org/abs/1706.01113v1 -/
theorem solution_inconsistent :
    printed 1 3 1 = 3/8 ∧ disp 1 3 1 = 1/4 := by norm_num [printed, disp]

theorem solution_isotropic (a d v c m : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hc : (a+d)*c = v) (hm : a*m = v*c) : m = disp a d v := by
  unfold disp
  rw [eq_div_iff (by positivity)]
  linear_combination (a+d)*hm + v*hc

theorem solution_second_order (a j v w y dy ddy r dr z : ℝ)
    (h : dy = v*r-a*y) (hd : ddy = v*dr-a*dy) (ht : dr = -j*(r-dy/w)+z) :
    ddy + damp a j v w*dy + j*a*y = v*z := by
  unfold damp
  rw [hd, ht]
  simp only [div_eq_mul_inv]
  linear_combination j*h

theorem solution_transition (a j v w : ℝ) (hw : 0 < w) :
    0 < damp a j v w ↔ j*v < (a+j)*w := by
  have e : damp a j v w * w = (a+j)*w-j*v := by unfold damp; field_simp; ring
  rw [← mul_pos_iff_of_pos_right hw, e, sub_pos]

theorem solution_transverse (a j b u m : ℝ) (ha : 0 < a) (hj : 0 < j)
    (hb : 0 < b) (hu : b*(j*a*m) = u) : m = u/(j*a*b) := by
  rw [eq_div_iff (by positivity)]
  linear_combination hu

theorem solution_threshold_example :
    damp 1 1 2 1 = 0 ∧ (1 : ℝ)+1*(1-1/2) = 3/2 := by
  norm_num [damp]

theorem solution_ou (b r c y : ℝ) (h : 2*b*c = r) :
    2*b*(c*(1-y)) + r*y = r := by rw [← h]; ring

end BioProblems.Proofs.FlockingCageVariance
