import Mathlib

namespace BioProblems.Statements.EpithelialTranslation

/- 2311.03102 · arXiv LaTeX eq:p to eq:kinematic_bc, UrForVy, Vy and V0 -/
open Real Filter
open scoped Topology

noncomputable def waveK (k r y : ℝ) : ℝ :=
  if k = r then (y-1/r)*exp (r*y)/(2*r)
  else (exp (k*y)-k/r*exp (r*y))/(k^2-r^2)

noncomputable def waveD (k r y : ℝ) : ℝ :=
  if k = r then y*exp (r*y)/2
  else (k*exp (k*y)-k*exp (r*y))/(k^2-r^2)

noncomputable def frontV (m r z i y : ℝ) : ℝ :=
  z/(m*r)*exp (r*y)+(2*z*waveK 2 r y-i*waveK 1 r y)/m

noncomputable def frontD (m r z i y : ℝ) : ℝ :=
  z/(m*r)*(r*exp (r*y))+(2*z*waveD 2 r y-i*waveD 1 r y)/m

theorem nonvacuous : waveK 1 1 0 = -1/2 ∧ waveK 2 2 0 = -1/8 := by
  norm_num [waveK]

end BioProblems.Statements.EpithelialTranslation
