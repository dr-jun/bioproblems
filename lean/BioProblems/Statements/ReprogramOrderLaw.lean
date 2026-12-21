import Mathlib

namespace BioProblems.Statements.ReprogramOrderLaw

/- PMC3990627, Figures 4–5 and Methods dNormal and AICc · https://doi.org/10.1371/journal.pone.0095304 -/
noncomputable def penalty (n k : ℝ) := 2*k+2*k*(k+1)/(n-k-1)
theorem nonvacuous : penalty 10 1 = 5/2 := by norm_num [penalty]

end BioProblems.Statements.ReprogramOrderLaw
