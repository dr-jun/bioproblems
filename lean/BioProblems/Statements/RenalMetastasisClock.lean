import Mathlib

namespace BioProblems.Statements.RenalMetastasisClock

/- PMC4658171, Eqs. 1–3, Fig. 3 and Table 1, Gomp-Exp growth · https://doi.org/10.1371/journal.pcbi.1004626 -/
noncomputable def rate (v a b l : ℝ) := min (l*v) ((a-b*Real.log v)*v)
theorem nonvacuous : rate 1 2 1 1 = 1 := by norm_num [rate]

end BioProblems.Statements.RenalMetastasisClock
