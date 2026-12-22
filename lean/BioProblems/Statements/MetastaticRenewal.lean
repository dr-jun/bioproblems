import Mathlib

namespace BioProblems.Statements.MetastaticRenewal

/- PMC3335074, Eqs. (1)–(3), Table 1 scenarios A, B, AR and BR · https://pmc.ncbi.nlm.nih.gov/articles/PMC3335074/ -/
noncomputable def offspring (m p x : ℝ) := m*p*x
theorem nonvacuous : offspring 1 2 3=6 := by norm_num [offspring]

end BioProblems.Statements.MetastaticRenewal
