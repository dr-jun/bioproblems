import Mathlib

namespace BioProblems.Statements.EpithelialStateRecovery

/- PMC6545815 · Eqs. (1)–(12), resting and migrating populations, viscoelastic response · https://pmc.ncbi.nlm.nih.gov/articles/PMC6545815/ -/
noncomputable def prodRate (a b c d : ℝ) := b*d+a*c+a*d
noncomputable def discrimin (a b c d : ℝ) := (a+b+c+d)^2-4*prodRate a b c d
theorem nonvacuous : discrimin 1 1 1 1 = 4 := by norm_num [discrimin,prodRate]

end BioProblems.Statements.EpithelialStateRecovery
