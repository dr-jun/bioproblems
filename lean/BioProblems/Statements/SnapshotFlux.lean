import Mathlib

namespace BioProblems.Statements.SnapshotFlux

/- PMC13557085 · Fig. 2 and Eqs. (1)–(2), (9)–(22) -/
noncomputable def vx (c d w x y : ℝ) := (c-d)*x-w*y
noncomputable def vy (c d w x y : ℝ) := (c-d)*y+w*x
noncomputable def growth (c x y : ℝ) := c*(2-x^2-y^2)
noncomputable def resid (c d w x y : ℝ) :=
  2*(c-d)-x*vx c d w x y-y*vy c d w x y-growth c x y-d*(x^2+y^2-2)
theorem nonvacuous : vy 0 1 0 1 0 ≠ vy 0 1 1 1 0 ∧ growth 1 0 0 ≠ growth 0 0 0 := by
  norm_num [vy,growth]

end BioProblems.Statements.SnapshotFlux
