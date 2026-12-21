import Mathlib

namespace BioProblems.Statements.DormancyScale

/- Results, Eqs. (1)–(18), passive, active, accumulating and reversible landscapes
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11873109.1/PMC11873109.1.xml -/

noncomputable def net (r d n f : ℝ) := r*n-d*n*f

theorem nonvacuous : net 1 2 3 (1/3) = 1 ∧ net 1 2 3 1 = -3 := by norm_num [net]

end BioProblems.Statements.DormancyScale
