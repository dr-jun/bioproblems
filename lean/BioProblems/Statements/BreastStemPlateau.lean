import Mathlib

namespace BioProblems.Statements.BreastStemPlateau

/- PMC3747506, Eqs. 1–3, Fig. 1c, Results paragraph on the steady-state plateau · https://doi.org/10.1038/srep02473 -/
def Plateau (g₀ g₁ b c d x y z : ℝ) : Prop :=
  g₀*x = 0 ∧ b*x + g₁*y = 0 ∧ c*y - d*z = 0

theorem nonvacuous : Plateau 0 (-1/4) (3/4) (3/4) 1 4 12 9 := by
  norm_num [Plateau]

end BioProblems.Statements.BreastStemPlateau
