import Mathlib

namespace BioProblems.Statements.AtorvastatinResponseAudit

/- PMC4485649 · Equations (1)–(6), Optimization of the formulations and predicted values · https://pmc.ncbi.nlm.nih.gov/articles/PMC4485649/ -/
noncomputable def size (x y z : ℝ) :=
  (-25.841)*x+1.263*y+1.644*z+0.364*x*y+0.416*x*z-0.056*y*z
noncomputable def alter (f k b c : ℝ) := f+k*(b^2-1)+c
theorem nonvacuous : (24.7:ℝ)+54.4+20.9=100 ∧ size 24.7 54.4 20.9=104.97554 := by
  norm_num [size]

end BioProblems.Statements.AtorvastatinResponseAudit
