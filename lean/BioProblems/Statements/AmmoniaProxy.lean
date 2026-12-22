import Mathlib

namespace BioProblems.Statements.AmmoniaProxy

/- PMC2905228 · PK and PD analysis, Table 3, Discussion on 24 h PAGN · https://pmc-oa-opendata.s3.amazonaws.com/PMC2905228.1/PMC2905228.1.xml -/
noncomputable def recovery (v x : ℝ) := v*x
theorem nonvacuous : recovery 2 5=10 := by norm_num [recovery]

end BioProblems.Statements.AmmoniaProxy
