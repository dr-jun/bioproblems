import Mathlib

/- exactForwardSingleStage, MILP, stoMILP, moreEffectiveConc and nestedEulerApprox
   https://arxiv.org/src/2111.02000 -/
namespace BioProblems.Statements.DiscreteChemoSchedule
noncomputable section

def step (x g w : ℝ) := (1-g)*x-w
def minusRule (x p s : ℝ) : Prop := x*p ≤ s
def plusRule (x p s : ℝ) : Prop := x ≤ s*p
theorem nonvacuous : minusRule 60 (1/2) 100 ∧ ¬ plusRule 60 (1/2) 100 := by
  norm_num [minusRule,plusRule]

end
end BioProblems.Statements.DiscreteChemoSchedule
