import Mathlib
-- Earlier statement retained in BioProblems.Statements.StemCellLicensingNicheCompetition

namespace BioProblems.Statements.StemNicheExtinction

/- PMC11829763, Supplement Eqs. S18 and S21–S26, stochastic implementation of vSL · https://doi.org/10.1242/dev.202796 -/
def drift (s l v a b c : ℝ) :=
  (s*v-a*s+b*l*v)+(a*s-b*l*v-2*c*l*(l-1))

theorem nonvacuous : drift 0 2 1 2 1 1 = -4 := by norm_num [drift]

end BioProblems.Statements.StemNicheExtinction
