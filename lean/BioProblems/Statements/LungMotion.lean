import Mathlib

namespace BioProblems.Statements.LungMotion

/- PMC13243196 · Eqs. (1)–(10), Tables 1–7, Supplement S1 -/
noncomputable def sqMargin (a b x : ℝ) := a^2+b^2+x^2
theorem nonvacuous : sqMargin 3 4 0 = 25 ∧ sqMargin 3 4 6 = 61 := by
  norm_num [sqMargin]

end BioProblems.Statements.LungMotion
