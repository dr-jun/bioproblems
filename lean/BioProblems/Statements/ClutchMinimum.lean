import Mathlib

namespace BioProblems.Statements.ClutchMinimum

/- PMC10393167 · Eqs 1–5 and Table 1, integrin binding and substrate motion · https://pmc-oa-opendata.s3.amazonaws.com/PMC10393167.1/PMC10393167.1.xml -/
noncomputable def offset (k h n D : ℝ) := k*D/(h+n*k)
theorem nonvacuous : offset 1 2 2 4 = 1 := by norm_num [offset]

end BioProblems.Statements.ClutchMinimum
