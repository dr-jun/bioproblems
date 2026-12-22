import BioProblems.Statements.ApicalDivisionGeometry

noncomputable section
namespace BioProblems.Proofs.ApicalDivisionGeometry
open BioProblems.Statements.ApicalDivisionGeometry

theorem solution_yield (L l k e : ℝ) (hk : 0 < k) :
    L < advance L l k e ↔ (1+e)*L < l := by
  unfold advance
  rw [lt_add_iff_pos_right,mul_pos_iff_of_pos_left hk,lt_max_iff]
  simp

theorem solution_overshoot (L l k e : ℝ) (h : (1+e)*L < l) :
    (1+e)*advance L l k e-l = (k*(1+e)-1)*(l-(1+e)*L) := by
  rw [advance, max_eq_left (sub_nonneg.mpr h.le)]
  ring

theorem solution_axes (x y : ℝ) :
    score x y = score x (-y) ∧
    2*(x^2+y^2) - score x y ^ 2 = (|x|-|y|)^2 := by
  refine ⟨by simp [score],?_⟩
  unfold score
  linear_combination -2*sq_abs x - 2*sq_abs y

theorem solution_sample_gap (p q e a b : ℝ)
    (hg : 2*e < p-q) (ha : |a-p| ≤ e) (hb : |b-q| ≤ e) : b<a := by
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]

theorem solution_tie :
    score 1 1 = score 1 (-1) ∧ (1:ℝ)*1+1*(-1)=0 := by norm_num [score]

end BioProblems.Proofs.ApicalDivisionGeometry
