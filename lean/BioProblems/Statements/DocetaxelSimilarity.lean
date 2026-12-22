import Mathlib

namespace BioProblems.Statements.DocetaxelSimilarity

/- PMC9704015 · Eqs 1–7, Tables 2, 4, 5 · https://pmc-oa-opendata.s3.amazonaws.com/PMC9704015.1/PMC9704015.1.xml -/
noncomputable def gain (x y : ℝ) := 100*(y-x)/x
theorem nonvacuous : gain 0.91 1.22 = 3100/91 := by norm_num [gain]

end BioProblems.Statements.DocetaxelSimilarity
