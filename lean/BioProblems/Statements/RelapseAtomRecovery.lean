import Mathlib

namespace BioProblems.Statements.RelapseAtomRecovery

/- PMC9451098, Eqs. 1, 2 and 10, TTR definition and Fig. 2 · https://doi.org/10.1371/journal.pcbi.1010444 -/
noncomputable def delay (v s d : ℝ) := max 0 (v+s-d)
theorem nonvacuous : delay 2 3 6 = 0 := by norm_num [delay]

end BioProblems.Statements.RelapseAtomRecovery
