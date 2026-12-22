import Mathlib

namespace BioProblems.Statements.SilencingLimit

/- PMC12002994 · Eqs. (1), (5)–(16), Figs. 1–4 -/
noncomputable def minimumRE (a c : ℝ) := a/(a+c)
noncomputable def bindRate (k s r m : ℝ) := k*(s-r)*m
theorem nonvacuous : minimumRE 1 3 = 1/4 ∧ bindRate 1 1 2 1 < 0 := by
  norm_num [minimumRE,bindRate]

end BioProblems.Statements.SilencingLimit
