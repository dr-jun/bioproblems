import Mathlib

namespace BioProblems.Statements.ChiralStress

/- 2010.15555 · Eq active_stress and Fig 2b–c, tilt relation · https://arxiv.org/src/2010.15555 -/
noncomputable def stress2 (a t x y : ℝ) : ℝ × ℝ := (a*x-2*t*y,a*y+2*t*x)
noncomputable def rotated2 (u v x y : ℝ) : ℝ × ℝ :=
  (u*(u*x-v*y)-v*(u*y+v*x),v*(u*x-v*y)+u*(u*y+v*x))
theorem nonvacuous : stress2 (-1) 0 1 0=(-1,0) := by norm_num [stress2]

end BioProblems.Statements.ChiralStress
