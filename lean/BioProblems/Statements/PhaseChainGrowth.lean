import Mathlib

namespace BioProblems.Statements.PhaseChainGrowth

/- PMC10257663, Fig. 1 and Methods Eqs. 1–12, 28-step chain · https://doi.org/10.1038/s41467-023-39122-z -/
noncomputable def growth (a b c d : ℝ) := 2*a*b-(a+c)*(b+d)
theorem nonvacuous : growth 1 1 0 0 = 1 := by norm_num [growth]

end BioProblems.Statements.PhaseChainGrowth
