import Mathlib

namespace BioProblems.Statements.ProgenitorFlux

/- PMC11556463 · Eqs 1–9 and Fig 2, migration and contact inhibition · https://pmc-oa-opendata.s3.amazonaws.com/PMC11556463.1/PMC11556463.1.xml -/
noncomputable def pair (x y h k : ℝ) := h*(y-x)+k*(x-y)
theorem nonvacuous : pair 1 0 (7/9) (8/9) = 1/9 := by norm_num [pair]

end BioProblems.Statements.ProgenitorFlux
