import Mathlib

namespace BioProblems.Statements.ArginineYield

/- PMC13581722 · Eqs. (1)–(8), Tables 1–2, Supplementary Table S1 -/
noncomputable def restored (b c d f : ℝ) := b*c-f*d
theorem nonvacuous : 0 < restored 158 1.62 (0.757*60.4) 0.999 := by
  norm_num [restored]

end BioProblems.Statements.ArginineYield
