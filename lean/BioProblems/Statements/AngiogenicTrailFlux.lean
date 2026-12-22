import Mathlib

namespace BioProblems.Statements.AngiogenicTrailFlux

/- PMC7900093 · Eqs. (1)–(7), no-flux conditions and asymptotic comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC7900093/ -/
noncomputable def tip (n e a b m f g : ℝ) :=
  f*(1-a*n-b*e)+g*n-m*n*(a*n+b*e)
noncomputable def trail (n a m f : ℝ) := m*n+a*n*(m*n+f)
noncomputable def snail (n e a b m f g : ℝ) := f+g*n-m*n*(a*n+b*e)

theorem nonvacuous : tip 1 0 0 0 1 0 1 = 1 ∧ trail 1 0 1 0 = 1 := by
  norm_num [tip, trail]

end BioProblems.Statements.AngiogenicTrailFlux
