import Mathlib

namespace BioProblems.Statements.InfantMaturation

/- PMC8616812 · Eqs. (2)–(5), Dosing simulations, Fig. 5 -/
noncomputable def renal (u g s G S : ℝ) := u * (g*G+s*S)
noncomputable def hill (x t : ℝ) := x/(x+t)
theorem nonvacuous : hill 1 1 = 1/2 ∧ renal 1 1 1 1 1 = 2 := by
  norm_num [renal,hill]

end BioProblems.Statements.InfantMaturation
