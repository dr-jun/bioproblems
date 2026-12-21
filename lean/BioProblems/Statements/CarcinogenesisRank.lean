import Mathlib

namespace BioProblems.Statements.CarcinogenesisRank

/- PMC2797326, Eqs 1–3, Tables 1–3 and Discussion · https://doi.org/10.1371/journal.pone.0008520 -/
def rowBound (w δ : ℝ) := w*δ
theorem nonvacuous : rowBound 2 1 = 2 := by norm_num [rowBound]

end BioProblems.Statements.CarcinogenesisRank
