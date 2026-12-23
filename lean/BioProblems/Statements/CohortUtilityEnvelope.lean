import Mathlib

namespace BioProblems.Statements.CohortUtilityEnvelope

/- PMC9618213 · Methods ICUR, Results Table 2, Figs 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9618213/ -/
noncomputable def net (q c w : ℝ) := q*w-c

theorem nonvacuous : net 12.30 3217 476 > net 10.92 2781 476 := by norm_num [net]

end BioProblems.Statements.CohortUtilityEnvelope
