import Mathlib

namespace BioProblems.Statements.DriverPathwayContexts

/- PMC12349879, Methods, EntCDP and ModSDP, Eqs. (1)–(2) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12349879/ -/
noncomputable def antiPenalty (k j : ℝ) := (k-j)/(k-1)
theorem nonvacuous : antiPenalty 3 1=1 := by norm_num [antiPenalty]

end BioProblems.Statements.DriverPathwayContexts
