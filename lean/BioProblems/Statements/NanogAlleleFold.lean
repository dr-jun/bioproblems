import Mathlib

namespace BioProblems.Statements.NanogAlleleFold

/- PMC5479053 · Eqs. (7)–(14), Fig. 2 A–C · https://pmc.ncbi.nlm.nih.gov/articles/PMC5479053/ -/
/-- g is the square of the half-activation parameter. -/
noncomputable def polyN (a g n : ℝ) := (n-a)*(g+n^2)-n^2
noncomputable def discN (a g : ℝ) :=
  4*g*((1/4-2*a)^3-(g-(-a^2+5*a/2+1/8))^2)
theorem nonvacuous :
    polyN (1/10) (1331/3600) (11/30) = 0 ∧ discN (1/10) (1331/14400) < 0 := by
  norm_num [polyN,discN]

end BioProblems.Statements.NanogAlleleFold
