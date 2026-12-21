import Mathlib

namespace BioProblems.Statements.SpheroidShellAmbiguity

/- PMC6976547 · Eqs. 1–4, spheroid growth with and without contact inhibition · https://pmc.ncbi.nlm.nih.gov/articles/PMC6976547/ -/
noncomputable def budget (r L : ℝ) := 2*r^3-(r+L)^3
theorem nonvacuous : budget 10 1=669 := by norm_num [budget]

end BioProblems.Statements.SpheroidShellAmbiguity
