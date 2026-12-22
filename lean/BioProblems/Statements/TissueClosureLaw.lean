import Mathlib

namespace BioProblems.Statements.TissueClosureLaw

/- 1608.07108 · LaTeX eqnV, rho_t3, kform2, mcf-circle, calibration1, eqn13bis -/
open Real
noncomputable def radiusBalance (b L a t : ℝ) := b-2*L*(1-exp (-a*t))/a
theorem nonvacuous : radiusBalance 4 4 1 0=4 := by norm_num [radiusBalance]

end BioProblems.Statements.TissueClosureLaw
