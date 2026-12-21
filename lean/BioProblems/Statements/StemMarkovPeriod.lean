import Mathlib

namespace BioProblems.Statements.StemMarkovPeriod

/- PMC3599082, threshold ergodic set, Eqs. 3–7 and discussion of aperiodicity · https://doi.org/10.1186/1687-4153-2013-4 -/
noncomputable def step (p q x : ℝ) := (1-p)*x + q*(1-x)
theorem nonvacuous : step 1 1 0 = 1 := by norm_num [step]

end BioProblems.Statements.StemMarkovPeriod
