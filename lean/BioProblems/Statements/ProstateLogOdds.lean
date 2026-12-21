import Mathlib

namespace BioProblems.Statements.ProstateLogOdds

/- PMC8070719, Supplement S1.1, Eqs. S1.1–S1.2, shared CTL killing term · https://doi.org/10.3390/cancers13081872 -/
noncomputable def frac (m n : ℝ) := m/(m+n)
theorem nonvacuous : frac 1 2 = 1/3 := by norm_num [frac]

end BioProblems.Statements.ProstateLogOdds
