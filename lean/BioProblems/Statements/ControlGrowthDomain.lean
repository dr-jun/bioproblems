import Mathlib

/- C1–C4, definition of U, foc:first, hinreichend and THM:SECOND:SUFF, displayed domain of the conclusion.
   https://arxiv.org/src/2009.07574 -/
namespace BioProblems.Statements.ControlGrowthDomain
noncomputable section

def cost (u v : ℝ) := (u^2+v^2)/2
def Box (x y : ℝ) : Prop := 1 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 1
theorem nonvacuous : Box 1 0 ∧ Box 2 1 ∧ cost 1 0 = 1/2 := by
  norm_num [Box,cost]

end
end BioProblems.Statements.ControlGrowthDomain
