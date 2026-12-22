import Mathlib

namespace BioProblems.Statements.EpithelialWaveConsistency

/- PMC7892579 · Eqs. (1)–(11), (19)–(41), (43)–(67), Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7892579/ -/
noncomputable def beta (a b c d : ℝ) := 13/12*(a-2*b+c)^2+1/4*d^2
theorem nonvacuous : beta 1 1 1 0 = 0 := by norm_num [beta]

end BioProblems.Statements.EpithelialWaveConsistency
