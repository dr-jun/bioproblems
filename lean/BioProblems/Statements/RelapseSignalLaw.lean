import Mathlib

namespace BioProblems.Statements.RelapseSignalLaw

/- Fig. 1A–B, Eqs. (1)–(5), MRD–TTR Hill function and validation
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8447492.1/PMC8447492.1.xml -/

noncomputable def childLaw (a z t : ℝ) := (1-2*a+z)+2*(a-z)*t+z*t^2
theorem nonvacuous : childLaw (1/2) 0 1=1 ∧ childLaw (1/2) (1/2) 1=1 := by
  norm_num [childLaw]

end BioProblems.Statements.RelapseSignalLaw
