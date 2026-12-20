import Mathlib

/- Sections III–IV, Eqs. (1)–(12).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4104531.1/PMC4104531.1.xml -/
namespace BioProblems.Statements.MyelomaLineageSignal
noncomputable section

def net (f a : ℝ) := (2*f-1)*a
def flux (f a : ℝ) := 2*(1-f)*a
theorem nonvacuous : net (1/2) 2 = 0 ∧ flux (1/2) 2 = 2 := by norm_num [net,flux]

end
end BioProblems.Statements.MyelomaLineageSignal
