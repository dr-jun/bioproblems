import Mathlib

namespace BioProblems.Statements.LineageTimingAsymmetry

/- PMC3851994 · Eqs. (1)–(10), Figs. 2, 8–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3851994/ -/
noncomputable def ramp (h u t : ℝ) := h*min (t/u) 1
theorem nonvacuous : ramp 10 2 2 - ramp 10 5 2 = 6 := by norm_num [ramp]

end BioProblems.Statements.LineageTimingAsymmetry
