import Mathlib

namespace BioProblems.Statements.Etv2Delta

/- PMC9458468 · Eqs 2–5, BioTIP Step C, Fig 6 · https://pmc-oa-opendata.s3.amazonaws.com/PMC9458468.1/PMC9458468.1.xml -/
noncomputable def shrink (l m x : ℝ) := l*m+(1-l)*x
theorem nonvacuous : shrink (1/2) (1/4) 0 = 1/8 := by norm_num [shrink]

end BioProblems.Statements.Etv2Delta
