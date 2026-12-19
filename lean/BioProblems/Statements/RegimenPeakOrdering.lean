import Mathlib

/- Sections 2–3, logitmodel, bayesian_hierarchical, dose-regimen toxicity model and final selection
   https://arxiv.org/src/2011.11480 -/
namespace BioProblems.Statements.RegimenPeakOrdering
noncomputable section

def hit (z a b : ℝ) : Prop := z ≤ max a b
def loss (x t : ℝ) : ℝ := (x-t)^2
def score (x : ℝ) : ℝ := x / (1+x)
theorem nonvacuous : hit 1 0 1 ∧ ¬ hit 2 0 1 ∧ loss (1/4) (1/2)=loss (3/4) (1/2) := by
  norm_num [hit,loss,max_def]

end
end BioProblems.Statements.RegimenPeakOrdering
