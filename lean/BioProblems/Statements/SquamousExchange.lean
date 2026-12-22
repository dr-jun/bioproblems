import Mathlib

namespace BioProblems.Statements.SquamousExchange

/- PMC12806389 · Cases 1–3, Figs. 1 and 10, Eqs. (1), (8)–(10), parameter table -/
noncomputable def edgeRate (j : ℕ) : ℝ := (5/100000)*(7/5)^j
theorem nonvacuous : edgeRate 1 = 0.00007 := by norm_num [edgeRate]

end BioProblems.Statements.SquamousExchange
