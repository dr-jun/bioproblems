import Mathlib

namespace BioProblems.Statements.HeatAdjointBudget

/- eq:system, boundary_cond, thm:wellposedness, thm:existence_opt_control, thm:diff_solution_op, first-order conditions
   https://arxiv.org/src/2604.24108 -/

noncomputable def heatVI (a b z c u : ℝ) : Prop :=
  ∀ v ∈ Set.Icc a b, 0 ≤ (z+c*u)*(v-u)
theorem nonvacuous : heatVI 0 1 (-2) 2 1 := by
  intro v _
  norm_num

end BioProblems.Statements.HeatAdjointBudget
