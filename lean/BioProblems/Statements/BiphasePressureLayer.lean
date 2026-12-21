import Mathlib

namespace BioProblems.Statements.BiphasePressureLayer

/- eq:pbp through eq:pbPtilde, prop:estim0, prop:expodec, prop:estimexpan, prop:pfrakk and prop:peps · https://arxiv.org/abs/2101.03400 -/
noncomputable def core (a b u v : ℝ) := (b*u+a*v)/(a+b)
theorem nonvacuous : core 1 1 3 1=2 := by norm_num [core]

end BioProblems.Statements.BiphasePressureLayer
