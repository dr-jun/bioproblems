import Mathlib

namespace BioProblems.Statements.OxygenBudgetProjection

/- arXiv:2608.18974 · Problem (P), SistemaControlado, funcionalObjetivo, adjoint_system_ode, VI_PMP_expanded and projection proposition · https://arxiv.org/abs/2608.18974 -/
def admissible (a b cap : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ a ≤ cap
theorem nonvacuous : admissible (1/3) (2/3) (1/2) := by norm_num [admissible]

end BioProblems.Statements.OxygenBudgetProjection
