import Mathlib

namespace BioProblems.Statements.VegfThresholdCompetition

/- arXiv:1606.07269 · Models 1, 2, 3.1, 3.2, reaction matrices, kinetic rate tables and Results · https://arxiv.org/abs/1606.07269 -/
noncomputable def series : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, l => (l-1)/l * series n (l-1)
theorem nonvacuous : series 1 2 = 1/2 := by norm_num [series]

end BioProblems.Statements.VegfThresholdCompetition
