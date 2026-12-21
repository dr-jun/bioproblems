import Mathlib

namespace BioProblems.Statements.MixtureExposure

/- PMC9292662, Equations 8–17, especially 15 · https://doi.org/10.1002/sim.8457 -/
def denomMix (p q w : ℝ) := p+w*q
theorem nonvacuous : denomMix (1/2) (3/4) 1 = 5/4 := by norm_num [denomMix]

end BioProblems.Statements.MixtureExposure
