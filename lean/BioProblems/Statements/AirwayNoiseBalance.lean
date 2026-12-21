import Mathlib

namespace BioProblems.Statements.AirwayNoiseBalance

/- PMC4948767, Table 1, Fig. 2, (2)–(19)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4948767.1/PMC4948767.1.xml -/

/-- Numerators of the two Lyapunov variances, with J = [-a,b; a-c,-d]. -/
noncomputable def diagX (a b c d u v w : ℝ) :=
  (d^2+(a*d-b*(a-c)))*u + 2*b*d*v + b^2*w
noncomputable def diagY (a b c d u v w : ℝ) :=
  (a-c)^2*u + 2*a*(a-c)*v + (a^2+(a*d-b*(a-c)))*w

theorem nonvacuous : diagX 1 0 0 1 2 (-3) 4 > 0 ∧ diagY 1 0 0 1 2 (-3) 4 > 0 := by
  norm_num [diagX, diagY]

end BioProblems.Statements.AirwayNoiseBalance
