import Mathlib

/- Model (1)–(5), (6)–(10), Results on scheduling and drug resistance.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7338613.1/PMC7338613.1.xml -/
namespace BioProblems.Statements.ImmuneBalance
noncomputable section

def need (r j k L g y : ℝ) := r*y*(j+k*y)*(L+g*y)
def perCapita (a b C c d r T y : ℝ) := a-b*C/(c+T)-d*r*y
theorem nonvacuous : need 1 1 1 1 1 1 = 4 ∧ perCapita 2 1 1 1 1 1 0 1 = 0 := by
  norm_num [need,perCapita]

end
end BioProblems.Statements.ImmuneBalance
