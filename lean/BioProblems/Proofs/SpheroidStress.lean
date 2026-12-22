import BioProblems.Statements.SpheroidStress
open BioProblems.Statements.SpheroidStress

namespace BioProblems.Proofs.SpheroidStress

/- 2412.16021 · energy-functional, target-stress-quadratic and spheroid kinematics · https://arxiv.org/src/2412.16021 -/
theorem solution_trace (W L R H a b x y z : ℝ) :
    target W L R H a x (x+y+z)+target W L R H b y (x+y+z)+
      target W L R H (R-a-b) z (x+y+z)=
    3*W+2*L*((R-H)*R-3*(R-H)^2/4+2*(x+y+z)) := by unfold target; ring
theorem solution_gap (W L R H a b x y t : ℝ) (hl : 0 < L) :
    target W L R H a x t=target W L R H b y t ↔ (R-H)*(a-b)=x-y := by
  have hs : target W L R H a x t-target W L R H b y t=
      2*L*((R-H)*(a-b)-(x-y)) := by unfold target; ring
  rw [← sub_eq_zero,hs,mul_eq_zero_iff_left (by positivity),sub_eq_zero]
theorem solution_constant (W L R H : ℝ) :
    target W L R H (R/3) 0 0=W+L*(R-H)*(R+3*H)/6 := by unfold target; ring
theorem solution_two_branches (W L R H S : ℝ) (hl : 0 < L) :
    target W L R H (R/3) 0 0 = target W L S H (S/3) 0 0 ↔ R=S ∨ R+S = -2*H := by
  rw [← sub_eq_zero,solution_constant,solution_constant]
  have e : W+L*(R-H)*(R+3*H)/6-(W+L*(S-H)*(S+3*H)/6) =
      (L/6)*((R-S)*(R+S- -2*H)) := by ring
  rw [e,mul_eq_zero_iff_left (by positivity),mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem solution_hidden : target 1 1 1 1 (1/3) 0 0 =
    target 1 1 (-3) 1 (-1) 0 0 := by norm_num [target]

end BioProblems.Proofs.SpheroidStress
