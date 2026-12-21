import Mathlib

namespace BioProblems.Statements.TherapyInverseLikelihood

/- Eqs. (3)–(7), (13)–(19), Analysis 1, Table 2 and Fig. 2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12330887.1/PMC12330887.1.xml -/

noncomputable def weight (σ D : ℝ) := Real.exp (D/(2*σ^2))
noncomputable def errorCost (σ D : ℝ) := Real.exp (-(D/(2*σ^2)))

theorem nonvacuous : weight 1 0 = 1 ∧ errorCost 1 0 = 1 := by
  norm_num [weight, errorCost]

end BioProblems.Statements.TherapyInverseLikelihood
