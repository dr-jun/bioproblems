import Mathlib

namespace BioProblems.Statements.SpheroidStress

/- 2412.16021 · energy-functional, target-stress-quadratic and spheroid kinematics · https://arxiv.org/src/2412.16021 -/
noncomputable def target (W L R H a x t : ℝ) :=
  W+2*L*((R-H)*a-(R-H)^2/4-x+t)
theorem nonvacuous : target 2 1 3 3 1 0 0 = 2 := by norm_num [target]

end BioProblems.Statements.SpheroidStress
