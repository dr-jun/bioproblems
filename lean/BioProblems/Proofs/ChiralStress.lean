import BioProblems.Statements.ChiralStress
open BioProblems.Statements.ChiralStress

namespace BioProblems.Proofs.ChiralStress

/- 2010.15555 · Eq active_stress and Fig 2b–c, tilt relation · https://arxiv.org/src/2010.15555 -/
open Real
theorem solution_scale (a t x y : ℝ) :
    (stress2 a t x y).1^2+(stress2 a t x y).2^2=(a^2+4*t^2)*(x^2+y^2) := by
  simp only [stress2]; ring
theorem solution_rotation (a t x y u v m : ℝ) (hc : m*(u^2-v^2)=a) (hs : m*(2*u*v)=2*t) :
    stress2 a t x y = (m*(rotated2 u v x y).1,m*(rotated2 u v x y).2) := by
  simp only [stress2,rotated2,Prod.mk.injEq]
  constructor
  · linear_combination -x*hc+y*hs
  · linear_combination -y*hc-x*hs
theorem solution_branch (a t m r : ℝ) (ha : a ≠ 0) (hm : m^2 = a^2+4*t^2)
    (h : (0:ℝ) < r) (hr : r^2=1+(2*t/a)^2) (hs : m*a>0) :
    a=m*cos (arctan (2*t/a)) ∧ 2*t=m*sin (arctan (2*t/a)) := by
  have hw : (r*a)^2=m^2 := by
    rw [mul_pow,hr,hm]; field_simp; ring
  have hk : m=r*a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with he | he
    · exact he.symm
    · nlinarith [mul_pos h (sq_pos_of_ne_zero ha)]
  rw [cos_arctan,sin_arctan,← hr,sqrt_sq h.le,hk]
  constructor <;> field_simp
theorem solution_wrong_sign :
    stress2 (-1) 0 1 0 ≠ rotated2 (Real.cos (Real.arctan (2*0/(-1))/2))
      (Real.sin (Real.arctan (2*0/(-1))/2)) 1 0 := by norm_num [stress2,rotated2]
theorem solution_zero_axial (t x y : ℝ) : stress2 0 t x y = (-(2*t)*y,2*t*x) := by
  simp [stress2]

end BioProblems.Proofs.ChiralStress
