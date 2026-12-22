import Mathlib

namespace BioProblems.Statements.AntigenResponseWindow

/- PMC8616073 · Eqs. (5)–(8), §§2.1–2.2, Figs. 1 and 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8616073/ -/
noncomputable def signal (x k : ℝ) := x^2/(k^2+x^2)
theorem nonvacuous : signal 4 2 - signal 1 2 = 3/5 := by norm_num [signal]

end BioProblems.Statements.AntigenResponseWindow
