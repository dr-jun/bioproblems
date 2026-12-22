import Mathlib

namespace BioProblems.Statements.StreamingStress

/- PMC4568448 · Eqs. (1)–(2) in fluorescence and PIV methods, Figs. 3B–D and 8 -/
noncomputable def streamingSq (m b c : ℝ) := m^2*(b^2+c^2)
theorem nonvacuous : streamingSq 1 1 (-1)=2 ∧ ((1:ℝ)+(-1))^2=0 := by norm_num [streamingSq]

end BioProblems.Statements.StreamingStress
