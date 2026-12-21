import Mathlib

namespace BioProblems.Statements.ExposureEquivalence

/- PMC9504927, Eqs 1–6b, Table 4 · https://doi.org/10.1002/cpt.2618 -/
def closer (a b c d : ℝ) := |d/c-1| < |b/a-1|
theorem nonvacuous : closer 52 60 41 40 := by norm_num [closer]

end BioProblems.Statements.ExposureEquivalence
