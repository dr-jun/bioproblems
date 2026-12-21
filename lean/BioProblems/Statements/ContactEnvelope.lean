import Mathlib

namespace BioProblems.Statements.ContactEnvelope

/- PMC8137148, Fig. 1 supplement 5, Fig. 6 and Methods on biochemical competition, n=3 · https://doi.org/10.7554/eLife.61011 -/
noncomputable def risk (a x : ℝ) := x^3/(a+x^3)
theorem nonvacuous : risk (1/8) (1/2) = 1/2 := by norm_num [risk]

end BioProblems.Statements.ContactEnvelope
