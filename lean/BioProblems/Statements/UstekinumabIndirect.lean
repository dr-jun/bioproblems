import Mathlib

namespace BioProblems.Statements.UstekinumabIndirect

/- PMC8538292, PK-PD model, parameter table footnote a and simulation endpoints · https://doi.org/10.3390/pharmaceutics13101587 -/
def response (f y q : ℝ) := q*f+(1-q)*y
theorem nonvacuous : response 120 80 (1/2)=100 := by norm_num [response]

end BioProblems.Statements.UstekinumabIndirect
