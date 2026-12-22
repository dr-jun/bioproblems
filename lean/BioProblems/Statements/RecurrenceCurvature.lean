import Mathlib

namespace BioProblems.Statements.RecurrenceCurvature

/- arXiv:2502.17455v1 · Assumptions 1–2, our_system, partial_derivatives_4, steady_recurrence_existence_3 and paragraph after F_H_0 · https://arxiv.org/abs/2502.17455v1 -/
noncomputable def supply (s r k b g m : ℝ) := r*(k-s)*(g+m+b*s)*(1+s)
noncomputable def lossStem (t s u k l : ℝ) := -(u*s*t*(l-t)/(k*l))
theorem nonvacuous : supply 0 1 100 1 1 1 = 200 := by norm_num [supply]

end BioProblems.Statements.RecurrenceCurvature
