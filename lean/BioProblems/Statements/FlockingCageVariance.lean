import Mathlib

namespace BioProblems.Statements.FlockingCageVariance

/- arXiv:1706.01113v1 · Model, phase diagram, Mean square displacement in the solid phases · https://arxiv.org/abs/1706.01113v1 -/
noncomputable def damp (a j v w : ℝ) := a+j*(1-v/w)
noncomputable def disp (a d v : ℝ) := v^2/(a*(a+d))
noncomputable def printed (a d v : ℝ) := v^2/(2*a)*(1-a/d)/(1-(a/d)^2)

theorem nonvacuous : 0 < disp 1 3 1 := by norm_num [disp]

end BioProblems.Statements.FlockingCageVariance
