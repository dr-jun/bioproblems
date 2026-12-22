import Mathlib

namespace BioProblems.Statements.CoMedication

/- PMC12107830 · Eqs. (1)–(7), Tables 3–4, Figs. 3–4 and S1 -/
noncomputable def kernel (x : ℝ) := 1/(x-1)
theorem nonvacuous : kernel 2 /2 - kernel (2^2) = 1/6 := by norm_num [kernel]

end BioProblems.Statements.CoMedication
