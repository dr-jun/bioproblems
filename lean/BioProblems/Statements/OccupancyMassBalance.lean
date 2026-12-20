import Mathlib

namespace BioProblems.Statements.OccupancyMassBalance

/- Cellular drug biodistribution, Eq. (1), Fig. 1 and 2, derivation from total and free target.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8114878.1/PMC8114878.1.xml -/

noncomputable def Physical (T D k b : ℝ) : Prop :=
  0 ≤ b ∧ b ≤ T ∧ b ≤ D ∧ (T-b)*(D-b)=k*b

theorem nonvacuous : Physical 2 2 1 1 := by norm_num [Physical]

end BioProblems.Statements.OccupancyMassBalance
