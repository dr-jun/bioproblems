import BioProblems.Statements.TumourCollisionBranch
open BioProblems.Statements.TumourCollisionBranch

namespace BioProblems.Proofs.TumourCollisionBranch

/- full_single_epsilon, scalingC_reduced_again and Sec. 6.2.1 · https://arxiv.org/abs/2609.26327 -/
theorem solution_branch (r c b g m F : ℝ) :
    let x := r*c*(1-m)
    let z := c*m*(1-m)
    x*m-r*z=0 ∧ c*g*m*(1-m)-g*z=0 ∧
    -r^2*b*x+r^3*(supply c b m F + F*z)=0 := by
  dsimp [supply]
  constructor
  · ring
  · constructor <;> ring
theorem solution_simple_zero (b r c g : ℝ) (hb : 0<b) (hr : 0<r)
    (hh : r*c*g<1+c) : 0 < b*r^3*(1+c-r*c*g) :=
  mul_pos (by positivity) (sub_pos.mpr hh)
theorem solution_spectral (a b d w : ℝ) (hw : 0<w) :
    (d-a*w^2=0 ∧ b*w-w^3=0) ↔ (b=w^2 ∧ d=a*b) := by
  constructor
  · rintro ⟨h,k⟩
    have hb : b=w^2 := by
      apply mul_right_cancel₀ hw.ne'
      nlinarith
    exact ⟨hb, by rw [hb]; linarith⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring
theorem solution_scaled_root (c g y : ℝ) (hc : 0<c) (hg : 0<g) :
    (1+c)*(1+c-c*g*y)=0 ↔ y=(1+c)/(c*g) := by
  rw [mul_eq_zero, or_iff_right (by linarith : (1:ℝ)+c≠0),eq_div_iff (by positivity)]
  constructor <;> intro h <;> nlinarith
theorem solution_convexity_counter : (1:ℝ)-2*(3/4)<0 := by norm_num
theorem solution_convexity (x : ℝ) : 0 < 1-2*x ↔ x < 1/2 := by
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.TumourCollisionBranch
