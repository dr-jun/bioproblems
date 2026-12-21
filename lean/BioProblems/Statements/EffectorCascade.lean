import Mathlib

namespace BioProblems.Statements.EffectorCascade

/- x1–x3, deterministic model, Figure 3 and BifCancer_r3
   https://arxiv.org/src/1411.7896 -/

noncomputable def hopfPoly (x : ℝ) := 95*x^3-45*x^2-134*x+36
noncomputable def rate (x : ℝ) := (2*x+5)*(1+x)/(10*x)
noncomputable def margin (x : ℝ) := (6-5*x)/10 * (3*x*(13*x^2+9*x-1)/(20*(x+1))) -
  9*x*(5*x-2)*(2*x^2-5)/(200*(x+1))
theorem nonvacuous : 0 < margin (3/10) ∧ margin (1/5) < 0 := by
  norm_num [margin]

end BioProblems.Statements.EffectorCascade
