import Mathlib

namespace BioProblems.Statements.GraftCloneFragmentation

/- PMC8351876, STAR Methods, Mathematical modeling, fragmentation and migration, Eqs. (S1)–(S10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8351876/ -/
noncomputable def drift (m u : ℝ) := m*u*(m/2)
theorem nonvacuous : drift 2 3=6 := by norm_num [drift]

end BioProblems.Statements.GraftCloneFragmentation
