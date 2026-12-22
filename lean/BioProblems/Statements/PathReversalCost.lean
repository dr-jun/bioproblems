import Mathlib

namespace BioProblems.Statements.PathReversalCost

/- 2504.08096 · Computational Reconstruction of Action, Fig entropy_production, trajectory loss derivation · https://arxiv.org/src/2504.08096 -/
noncomputable def cost (p : ℝ) := -Real.log p
noncomputable def ce (q p : ℝ) := q*cost p + (1-q)*cost (1-p)
theorem nonvacuous : (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < 1 := by norm_num

end BioProblems.Statements.PathReversalCost
