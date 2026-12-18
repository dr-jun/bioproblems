import BioProblems.Statements.InvasionEnergyWindow

open BioProblems.Statements.InvasionEnergyWindow

/- model, ini, thm1–thm3, P_h-matrix, ec_differentiate and group1r
   https://arxiv.org/src/2302.04765 -/
namespace BioProblems.Proofs.InvasionEnergyWindow
noncomputable section

theorem solution_factor (u b h e a d : ℝ) :
    4*u*det4 u b h e a d =
    (4*u*b-a^2)*(4*u*b*(1+h)-(a+d)^2)-(2*u*(e-b*h-2*b)+a*(a+d))^2 := by unfold det4; ring
theorem solution_positive (u b h e a d : ℝ) (hu : 0 < u)
    (h1 : a^2 < 4*u*b) (h2 : (a+d)^2 < 4*u*b*(1+h))
    (he : 2*u*(e-b*h-2*b)+a*(a+d)=0) : 0 < det4 u b h e a d := by
  have hh := solution_factor u b h e a d
  rw [he, zero_pow (by decide : 2 ≠ 0),sub_zero] at hh
  exact pos_of_mul_pos_right (hh.symm ▸ mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2) : 0 < 4*u*det4 u b h e a d) (by positivity)
theorem solution_boundary (x v : ℝ) (h : 0 ≤ x) (k : x ≤ 1) (hv : 1 ≤ v) :
    v*x^2 ≤ x^2+(v-1)*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (mul_nonneg h (sub_nonneg.mpr k))]
theorem solution_weight (a b x : ℝ) : (a+b*x)^2-4*a*b*x=(a-b*x)^2 := by ring

end
end BioProblems.Proofs.InvasionEnergyWindow
