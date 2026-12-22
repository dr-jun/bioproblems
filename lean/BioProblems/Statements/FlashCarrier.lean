import Mathlib

namespace BioProblems.Statements.FlashCarrier

/- 2510.10786 · Eqs liquid, flash, kinetics, z, dndt, u, kinetics1 and kinsol · https://arxiv.org/src/2510.10786 -/
noncomputable def slopeU (u z n g h t r : ℝ) :=
  u/z*(1+h*(g/n-r/t)/3)
theorem nonvacuous : slopeU 1 1 1 0 1 1 (1/2) = 5/6 := by norm_num [slopeU]

end BioProblems.Statements.FlashCarrier
