import Mathlib

namespace BioProblems.Statements.EpimutationGroundState

/- Eqs. (1)–(18), Theorems 1–2 and Appendix 1 (19)–(25)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4994266.1/PMC4994266.1.xml -/

noncomputable def adjusted (g e c : ℝ) := g-e*c/(e+c)
theorem nonvacuous : adjusted 2 1 1 = 3/2 := by norm_num [adjusted]

end BioProblems.Statements.EpimutationGroundState
