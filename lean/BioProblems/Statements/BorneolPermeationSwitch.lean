import Mathlib

namespace BioProblems.Statements.BorneolPermeationSwitch

/- PMC5000745, Table 1, Eqs 1–5, Figs 7–10 · https://doi.org/10.3390/ijms17081349 -/
def amount (c prev : ℝ) := 10*c+prev
theorem nonvacuous : amount 1 1=11 := by norm_num [amount]

end BioProblems.Statements.BorneolPermeationSwitch
