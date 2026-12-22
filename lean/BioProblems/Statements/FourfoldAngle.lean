import Mathlib

namespace BioProblems.Statements.FourfoldAngle

/- 1609.08696 · Eqs c1–c2, cond1–cond3, Fig example and proof:calc · https://arxiv.org/src/1609.08696 -/
open Real
noncomputable def force (x r : ℝ) : ℝ × ℝ := (cos x-r*sin x,sin x+r*cos x)
noncomputable def sqSize (v : ℝ × ℝ) := v.1^2+v.2^2
noncomputable def cost (d a b : ℝ) :=
  (1+cos d-b*sin d)^2 + (a+sin d+b*cos d)^2
noncomputable def moving (a b c d : ℝ × ℝ) (g : ℝ) : Prop :=
  sqSize (a+b-c-d) < 4*g^2 ∧ sqSize (b+c-a-d) < 4*g^2
theorem nonvacuous : force 0 0 + force (π/2) 0 + force π 0 + force (π+π/2) 0 = 0 ∧
    1 < cost (π/2) 0 0 := by
  norm_num [force,cost,Real.sin_add,Real.cos_add,Prod.ext_iff]

end BioProblems.Statements.FourfoldAngle
