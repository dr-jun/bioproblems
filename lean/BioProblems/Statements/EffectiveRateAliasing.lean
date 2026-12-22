import Mathlib

namespace BioProblems.Statements.EffectiveRateAliasing

/- PMC13132453 · Eqs. (1)–(3), model reduction and Eqs. (6)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC13132453/ -/
noncomputable def eff (a b f k l : ℝ) := 2*a*f/(b+a)*(k/l)^2
theorem nonvacuous : eff 1 1 1 1 1 = 1 ∧ eff 2 2 1 3 3 = 1 := by norm_num [eff]

end BioProblems.Statements.EffectiveRateAliasing
