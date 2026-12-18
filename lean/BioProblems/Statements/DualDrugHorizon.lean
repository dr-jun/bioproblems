import Mathlib

/- Eqs. (1), (7)–(13), (21)–(23), Remark 4 and numerical comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8675840.1/PMC8675840.1.xml -/
namespace BioProblems.Statements.DualDrugHorizon
noncomputable section

def killDerivative (x a y c : ℝ) := -(c*x*y)/(a+x)
theorem nonvacuous : killDerivative 1 1 1 1 = -1/2 := by norm_num [killDerivative]

end
end BioProblems.Statements.DualDrugHorizon
