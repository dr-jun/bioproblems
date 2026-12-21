import Mathlib

namespace BioProblems.Statements.AngiogenesisDelay

/- nonlinear, Sta, Ang, Ang2, Ang2tau, Op and Discussion conjectures 1–2 · https://arxiv.org/abs/1105.3260 -/
noncomputable def target (z L D : ℝ) := (L+D)*z^3/(L+D*z^2)
theorem nonvacuous : target 2 1 1 = 16/5 := by norm_num [target]

end BioProblems.Statements.AngiogenesisDelay
