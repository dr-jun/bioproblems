import Mathlib

namespace BioProblems.Statements.MotileAlignment

/- eq:angular_direction_both_pa_noise, eq:globalorderparameterP and eq:meanclustersize · https://arxiv.org/abs/2406.14196 -/
noncomputable def orderSecond (N q u : ℝ) := (N+q*(N^2*u-N))/N^2
theorem nonvacuous : orderSecond 2 1 1 = 1 := by norm_num [orderSecond]

end BioProblems.Statements.MotileAlignment
