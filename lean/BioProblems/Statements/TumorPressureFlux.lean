import Mathlib

namespace BioProblems.Statements.TumorPressureFlux

/- PMC3734291, Eqs 12–13 and 20–23 · https://doi.org/10.1371/journal.pone.0070395 -/
def flux (a P p : ℝ) := a*(P-p)
theorem nonvacuous : flux 1 2 1 = 1 := by norm_num [flux]

end BioProblems.Statements.TumorPressureFlux
