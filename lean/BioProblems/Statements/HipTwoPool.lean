import Mathlib

namespace BioProblems.Statements.HipTwoPool

/- PMC8492877 · PK simulations, Tables 2–3, Figs. 4–5 -/
noncomputable def poly (a b c x : ℝ) := x^2-(a+b+c)*x+a*c
noncomputable def mix (u v w t : ℝ) :=
  w*Real.exp (-u*t)+(1-w)*Real.exp (-v*t)
theorem nonvacuous : poly 1 1 2 2 < 0 ∧ mix 2 1 (1/2) 0 = 1 := by
  norm_num [poly,mix]

end BioProblems.Statements.HipTwoPool
