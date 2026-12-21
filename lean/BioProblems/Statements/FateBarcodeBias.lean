import Mathlib

namespace BioProblems.Statements.FateBarcodeBias

/- PMC9708097, STAR Methods, count graph process 2, split, stochastic coal and stochastic asymm coal · https://doi.org/10.1016/j.cell.2022.10.028 -/
def marg (a b c : ℕ) : ℕ × ℕ := (2*a+c,2*b+c)
theorem nonvacuous : marg 4 4 4 = (12,12) ∧ marg 6 6 0 = (12,12) := by decide

end BioProblems.Statements.FateBarcodeBias
