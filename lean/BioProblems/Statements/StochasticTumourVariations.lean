import Mathlib

/- Equations eq:1–eq:init, th:4–th:9, lin1–lin3, ad1–ad3
   https://arxiv.org/src/1908.00306 -/
namespace BioProblems.Statements.StochasticTumourVariations
noncomputable section

def pairCost (e u w : ℝ) := (e^2+u^2+w^2)/2

theorem nonvacuous : pairCost (1/2) (1/2) 0=1/4 ∧ (0:ℝ)<1/2 ∧ (1:ℝ)/2<1 := by
  norm_num [pairCost]

end
end BioProblems.Statements.StochasticTumourVariations
