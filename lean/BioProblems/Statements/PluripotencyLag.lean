import Mathlib

namespace BioProblems.Statements.PluripotencyLag

/- PMC10192714 · Fluorescence correlation spectroscopy Eq. (1), Figs. 3–4 -/
noncomputable def lagMoment (a b u v : ℝ) (n : ℕ) := a*u^n+b*v^n
theorem nonvacuous : lagMoment (1/3) (1/3) (1/4) (1/2) 1=1/4 := by
  norm_num [lagMoment]

end BioProblems.Statements.PluripotencyLag
