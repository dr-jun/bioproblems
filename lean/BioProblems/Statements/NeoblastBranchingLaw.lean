import Mathlib

namespace BioProblems.Statements.NeoblastBranchingLaw

/- Fig. 2, Eqs. (1)–(2), Simulation of colony growth, Fig. 4 supplement
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12286600.1/PMC12286600.1.xml -/

noncomputable def offspring (p q x : ℝ) := q+(1-p-q)*x+p*x^2
theorem nonvacuous : offspring (1/2) (1/4) 1=1 := by norm_num [offspring]

end BioProblems.Statements.NeoblastBranchingLaw
