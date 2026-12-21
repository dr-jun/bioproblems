import Mathlib

namespace BioProblems.Statements.EmtPotentialTrace

/- PMC8553640, Eqs. 1–3, 6–11 and the 16-component EMT network · https://doi.org/10.1016/j.bpj.2021.08.043 -/
noncomputable def lag (v f d h : ℝ) := (v-f)^2/(4*d)+h/2
theorem nonvacuous : lag 0 0 1 (-16) = -8 := by norm_num [lag]

end BioProblems.Statements.EmtPotentialTrace
