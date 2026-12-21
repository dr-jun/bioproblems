import Mathlib

namespace BioProblems.Statements.SkinFold

/- Methods Model description e177, Table 1, Figs 4–5, S3 · https://doi.org/10.1371/journal.pone.0019895 -/
def cubic (a b c d x : ℝ) := a*x^3 + b*x^2 + c*x + d
def disc (a b c d : ℝ) := b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

theorem nonvacuous : cubic 1 0 (-3) 2 1 = 0 ∧ disc 1 0 (-3) 2 = 0 := by
  norm_num [cubic, disc]

end BioProblems.Statements.SkinFold
