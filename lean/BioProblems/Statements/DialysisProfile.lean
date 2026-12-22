import Mathlib

namespace BioProblems.Statements.DialysisProfile

/- PMC8071675 · Methods RSS, Fig. 2, Tables 2–3 -/
noncomputable def profileLoss (A B C x : ℝ) := A*x^2-2*B*x+C
theorem nonvacuous : profileLoss 2 3 5 (3/2)=1/2 := by norm_num [profileLoss]

end BioProblems.Statements.DialysisProfile
