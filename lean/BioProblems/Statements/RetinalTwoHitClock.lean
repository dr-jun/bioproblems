import Mathlib

namespace BioProblems.Statements.RetinalTwoHitClock

/- PMC12202645, Eqs. 1–7, Figs. 3–8 and Table 1 · https://doi.org/10.1007/s11538-025-01483-5 -/
noncomputable def twoHit (x : ℝ) := 1-(1+x)*Real.exp (-x)
theorem nonvacuous : twoHit 0 = 0 := by norm_num [twoHit]

end BioProblems.Statements.RetinalTwoHitClock
