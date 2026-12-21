import Mathlib

namespace BioProblems.Statements.IronPortalBalance

/- PBPK model development (1)–(9), Tables 1–2, healthy and deficient states
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11870943.1/PMC11870943.1.xml -/

noncomputable def budget (q c r v loss : ℝ) := q*c-r*v-loss*c
theorem nonvacuous : budget 1 2 1 1 1 = -1 := by norm_num [budget]

end BioProblems.Statements.IronPortalBalance
