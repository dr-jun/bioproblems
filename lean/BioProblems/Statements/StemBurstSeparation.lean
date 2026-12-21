import Mathlib

namespace BioProblems.Statements.StemBurstSeparation

/- PMC4104113, ufd1, Figs 2, 4 and 5 · https://doi.org/10.1016/j.molcel.2014.06.029 -/
def spread (p u v : ℝ) := p*(1-p)*(u-v)^2
theorem nonvacuous : spread (1/2) 1 3 = 1 := by norm_num [spread]

end BioProblems.Statements.StemBurstSeparation
