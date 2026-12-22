import Mathlib

namespace BioProblems.Statements.FrontPersistence

/- PMC6004317 · Eqs. (1), (2), (4)–(6), cell tracking and Brownian dynamics model -/
noncomputable def msdLag (a r t : ℝ) (i : ℕ) := a*((i:ℝ)*t-1+r^i)
noncomputable def msdDiff (f : ℕ → ℝ) (i : ℕ) := f (i+2)-2*f (i+1)+f i
theorem nonvacuous : msdDiff (msdLag 4 (1/2) (Real.log 2)) 0=1 := by
  norm_num [msdDiff,msdLag]
  ring

end BioProblems.Statements.FrontPersistence
