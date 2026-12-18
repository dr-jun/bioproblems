import Mathlib

/- Step 1, Eqs. (1)–(9), Fig. 2 and Step 2 design
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6156772.1/PMC6156772.1.xml -/
namespace BioProblems.Statements.DispersionFlowIdentification
noncomputable section

def slopeNumerator (e a b : ℝ) := (a-b)*e-a^2
theorem nonvacuous : slopeNumerator (1/2) (1/2) (1/4) < 0 := by
 norm_num [slopeNumerator]

end
end BioProblems.Statements.DispersionFlowIdentification
