import Mathlib

namespace BioProblems.Statements.VesselSinkBalance

/- PMC4687979, protein steady-state equation after Eq. 5 and zero Neumann boundary · https://doi.org/10.4137/CIN.S35374 -/
noncomputable def net (a b d p : ℝ) := a*(1-p)-b-d*p
theorem nonvacuous : net 1 2 1 (-1/2) = 0 := by norm_num [net]

end BioProblems.Statements.VesselSinkBalance
