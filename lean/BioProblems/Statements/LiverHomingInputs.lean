import Mathlib

namespace BioProblems.Statements.LiverHomingInputs

/- PMC6286806 · Eqs. (1)–(4), Table 1, Modelling results · https://pmc.ncbi.nlm.nih.gov/articles/PMC6286806/ -/
noncomputable def uptake (a b K g B S x : ℝ) := a*B+b*S*(1-x/K)-g*x
theorem nonvacuous : uptake 2 1 1 1 1 1 1 = 1 ∧ uptake 2 1 1 1 1 1 0 = 3 := by
  norm_num [uptake]

end BioProblems.Statements.LiverHomingInputs
