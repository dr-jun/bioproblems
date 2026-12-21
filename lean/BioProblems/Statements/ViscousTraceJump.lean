import Mathlib

namespace BioProblems.Statements.ViscousTraceJump

/- eq:plim, One dimensional traveling waves, eqtwpos, eqtwneg, Wxpos, Gex
   https://arxiv.org/src/1409.6007 -/

noncomputable def speed (P a b : ℝ) := P/(a+b)
noncomputable def jump (P a b : ℝ) := P*a/b
noncomputable def occupied (x : ℝ) : Prop := x < 0

theorem nonvacuous : speed 7 (3/4) (5/4) = 7/2 ∧ jump 7 (3/4) (5/4) = 21/5 ∧ occupied (-1) := by
  norm_num [speed, jump, occupied]

end BioProblems.Statements.ViscousTraceJump
