import Mathlib

namespace BioProblems.Statements.QuartetDesign

/- 2503.13925 · Partition counts preceding Fig quartet_prop and Empirical vs. Theoretical Results · https://arxiv.org/src/2503.13925 -/
noncomputable def known (k : ℝ) := 3*(k-1)*(2*k-3)/k^3
theorem nonvacuous : known 4 = 45/64 := by norm_num [known]

end BioProblems.Statements.QuartetDesign
