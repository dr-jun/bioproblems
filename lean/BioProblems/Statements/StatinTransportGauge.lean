import Mathlib

namespace BioProblems.Statements.StatinTransportGauge

/- PMC3117731, Eqs 1–13, Fig 3, additional file 7 · https://doi.org/10.1186/1752-0509-5-66 -/
def net (i e p x y : ℝ) := i*x-e*y+p*(x-y)
theorem nonvacuous : net 1 1 1 2 1=2 := by norm_num [net]

end BioProblems.Statements.StatinTransportGauge
