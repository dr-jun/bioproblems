import Mathlib

namespace BioProblems.Statements.DelayedTumorClock

/- eq:KPcells, eq:KPil, jump matrix ν, propensities 1–6, fig:C0.035-pdf · https://arxiv.org/abs/1208.3855 -/
def drift (n r b e : ℝ) := r*n-r*b*n*(n-1)-e
theorem nonvacuous : drift 1 1 2 0 = 1 := by norm_num [drift]

end BioProblems.Statements.DelayedTumorClock
