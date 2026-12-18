import Mathlib

/- CH2, nutr, A1–A4, b:logi2, THM:WEAK, wf:sigma, THM:WEAK:2d3d and sig:infty
   https://arxiv.org/src/2202.11007 -/
namespace BioProblems.Statements.NutrientLogisticControl
noncomputable section

def netRate (a b m r : ℝ) := a*m-b*r
theorem nonvacuous : netRate 1 1 2 4 < 0 := by norm_num [netRate]

end
end BioProblems.Statements.NutrientLogisticControl
