import Mathlib

namespace BioProblems.Statements.FibrosisWoundClosure

/- PMC12445294 · Wound area analysis at 0, 12, 24, 36, 48 h and migration results · https://pmc.ncbi.nlm.nih.gov/articles/PMC12445294/ -/
noncomputable def areaLeft (t a : ℝ) := 100*t/a
noncomputable def closurePct (t a : ℝ) := 100*(a-t)/a
theorem nonvacuous : closurePct 2 5 = 60 := by norm_num [closurePct]

end BioProblems.Statements.FibrosisWoundClosure
