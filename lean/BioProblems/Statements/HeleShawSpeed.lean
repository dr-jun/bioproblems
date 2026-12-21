import Mathlib

namespace BioProblems.Statements.HeleShawSpeed

/- general_all, invivo_v0, bifurcation_fcnal, E, rem:F1, mainthm
   https://arxiv.org/src/2404.16353 -/

noncomputable def uptake (a h : ℝ) := 1/(2*(a+1))-1/(2*h)
noncomputable def required (a l : ℝ) := l^2/(2*a*(a+1))
noncomputable def dispersion (a b d l : ℝ) := (a-l)/(a+1)+(l-b)/(b+d)
theorem nonvacuous : ∃ a b d : ℝ, 0 < a ∧ a < b ∧ 1 < d ∧ b^2 = a^2 + 1^2 ∧ d^2 = 1 + 1^2 := by
  refine ⟨3/4,5/4,Real.sqrt 2,by norm_num,by norm_num,?_,by norm_num,?_⟩
  · exact (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 (by norm_num)
  · norm_num [Real.sq_sqrt]

end BioProblems.Statements.HeleShawSpeed
