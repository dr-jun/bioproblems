import Mathlib

namespace BioProblems.Statements.BeadRecovery

/- PMC13206145 · Sect 4.8, Eq 3, Figs 8–9 · https://pmc-oa-opendata.s3.amazonaws.com/PMC13206145.1/PMC13206145.1.xml -/
noncomputable def pct (a q : ℝ) := 100*a/q
theorem nonvacuous : pct 41 100 = 41 := by norm_num [pct]

end BioProblems.Statements.BeadRecovery
