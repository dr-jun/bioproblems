import BioProblems.Statements.CortisolPumpCalibration

open BioProblems.Statements.CortisolPumpCalibration

/- Equations 1–11 and time-dependent model in Methods
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8224376.1/PMC8224376.1.xml -/
namespace BioProblems.Proofs.CortisolPumpCalibration
noncomputable section

theorem solution_switch :
    moveC 1 2 (1/2) (1/4) 0 (1/2) = 1/8 ∧ (1:ℝ)/4* (1/4) ≠ 1/8 := by
  norm_num [moveC]

theorem solution_composition (a k A B P Q D C : ℝ) :
    moveC a k P Q (A*D) (moveC a k A B D C) = moveC a k (P*A) (Q*B) D C := by
  unfold moveC
  ring

theorem solution_decay_pair (x y z w L P : ℝ)
    (h : z=L*y-P*x) (g : w=L*z-P*y) (hd : x*z-y^2≠0) :
    L=(x*w-y*z)/(x*z-y^2) ∧ P=(y*w-z^2)/(x*z-y^2) := by
  constructor
  · rw [eq_div_iff hd]
    rw [g,h]
    ring
  · rw [eq_div_iff hd]
    rw [g,h]
    ring

theorem solution_exchange (a k A B D C : ℝ) (h : a≠k) :
    moveC a k A B D C - moveC k a B A D C = (B-A)*(C+D) := by
  unfold moveC
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm]
  ring

theorem solution_mean (n S : ℝ) (hn : 0<n) :
    loss n S=(n+1)/n*loss (n+1) S ∧ loss 1 2 ≠ loss 2 2 := by
  unfold loss
  constructor
  · field_simp
  · norm_num

theorem solution_history : ¬∃ x : ℝ, 0<x ∧ x≤1-1 := by
  rintro ⟨x,hx,hy⟩
  linarith

theorem solution_radius (r v : ℝ) (hr : 0<r) :
    (3*r^2)*(-v) = -(3*v/r)*r^3 := by
  field_simp

end
end BioProblems.Proofs.CortisolPumpCalibration
