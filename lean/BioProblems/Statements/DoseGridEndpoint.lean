import Mathlib

namespace BioProblems.Statements.DoseGridEndpoint

/- PMC8932137, Design methods 1, 2, 5 and 6, discussion of uniform support · https://doi.org/10.1002/pst.1955 -/
def admissible (cdf a : ℝ) : Prop := cdf < a
theorem nonvacuous : admissible 0 (1/4) := by norm_num [admissible]

end BioProblems.Statements.DoseGridEndpoint
