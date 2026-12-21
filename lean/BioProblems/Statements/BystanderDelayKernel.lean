import Mathlib

namespace BioProblems.Statements.BystanderDelayKernel

/- Methods Eq. 1–9, direct and bystander effects, Results and discussion
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8560015.1/PMC8560015.1.xml -/

noncomputable def killLog (x y d b : ℝ) := x*d+y*b
theorem nonvacuous : killLog 1 2 1 1=3 := by norm_num [killLog]

end BioProblems.Statements.BystanderDelayKernel
