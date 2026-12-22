import Mathlib

namespace BioProblems.Statements.EmbryoCountBalance

/- PMC4725202 · Materials and methods Eq. (1), Figs. 1D–E, 2C and 3A -/
def viable (n d m : ℤ) := n+d-m
theorem nonvacuous : viable 4 2 1=5 ∧ viable 4 3 2=5 := by decide

end BioProblems.Statements.EmbryoCountBalance
