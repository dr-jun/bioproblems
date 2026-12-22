import Mathlib

namespace BioProblems.Statements.TravelEnergy

/- 1910.10425 · nq_nu, end-con, main_thm (i)–(ii), finite-time estimates and contraction · https://arxiv.org/src/1910.10425 -/
def shock (m b q s : ℝ) : Prop := b > 0 ∧ b < m ∧ 0 < s ∧ s^2+q*s=b
theorem nonvacuous : shock (1001/1000) 1 0 1 := by norm_num [shock]

end BioProblems.Statements.TravelEnergy
