import Mathlib

namespace BioProblems.Statements.LungHistogramInverse

/- PMC4761430, Methods §2.2–2.3, Eq. 1 and Fig. 4 · https://doi.org/10.1088/0031-9155/60/17/6719 -/
noncomputable def cumulative (x : ℝ) := Real.exp (-x)
theorem nonvacuous : cumulative 0 = 1 := by norm_num [cumulative]

end BioProblems.Statements.LungHistogramInverse
