import Mathlib

namespace BioProblems.Statements.EmbryoSignalSharing

/- PMC7971879 · Eqs. (1)–(9), S1 Text Eqs. (7)–(12), Table S2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7971879/ -/
noncomputable def gate (K x : ℝ) := x/(K+x)
theorem nonvacuous : gate 1 0 = 0 ∧ gate 1 1 = 1/2 := by norm_num [gate]

end BioProblems.Statements.EmbryoSignalSharing
