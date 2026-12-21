import Mathlib

namespace BioProblems.Statements.TumorFluidExchange

/- PMC3694139, Eqs 1–3, 8–16, Fig. 6 and numerical method · https://doi.org/10.1371/journal.pone.0067025 -/
def flux (l b t w : ℝ) := l*(b-t-w)
theorem nonvacuous : flux 2 5 2 1=4 := by norm_num [flux]

end BioProblems.Statements.TumorFluidExchange
