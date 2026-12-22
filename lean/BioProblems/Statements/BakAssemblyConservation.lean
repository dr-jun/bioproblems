import Mathlib

namespace BioProblems.Statements.BakAssemblyConservation

/- PMC5095668 · Fig. 2, Models I and II, Eqs. (1)–(17) and Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5095668/ -/
noncomputable def errorTerm (a b c d : ℝ) := a-2*b+2*c-2*d
theorem nonvacuous : errorTerm 1 0 0 0 = 1 := by norm_num [errorTerm]

end BioProblems.Statements.BakAssemblyConservation
