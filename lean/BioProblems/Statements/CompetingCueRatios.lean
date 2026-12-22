import Mathlib

namespace BioProblems.Statements.CompetingCueRatios

/- 2410.12081 · LaTeX Pchem1, Pmech, Pchem2, PCIL and Fig. 3 -/
noncomputable def autoScore (e h n : ℝ) := e^3*n/(e+h)
theorem nonvacuous : autoScore 2 1 3=8 := by norm_num [autoScore]

end BioProblems.Statements.CompetingCueRatios
