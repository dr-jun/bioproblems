import Mathlib

namespace BioProblems.Statements.HypertensionEconomicBound

/- PMC7803450 · Methods (ICER and decision threshold), Results, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7803450/ -/
noncomputable def net (v c q : ℝ) := v*q-c

theorem nonvacuous : net 20000 10017 1 = 9983 := by norm_num [net]

end BioProblems.Statements.HypertensionEconomicBound
