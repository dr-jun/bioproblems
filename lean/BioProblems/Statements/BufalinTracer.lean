import Mathlib

namespace BioProblems.Statements.BufalinTracer

/- PMC5238771 · Pharmacokinetic studies, Fig 4, Table 2 and two exponential fits · https://pmc-oa-opendata.s3.amazonaws.com/PMC5238771.1/PMC5238771.1.xml -/
noncomputable def area (A B a b : ℝ) := A/a+B/b
theorem nonvacuous : area 39.983 1.247 1 0.001 = 1286.983 := by norm_num [area]

end BioProblems.Statements.BufalinTracer
