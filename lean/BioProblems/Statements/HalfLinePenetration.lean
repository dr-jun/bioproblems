import Mathlib

namespace BioProblems.Statements.HalfLinePenetration

/- Stokeslets (1)–(4), Brownian motion (5), cell-free comparison (6)–(7), Figs. 5, 8–10
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5702122.1/PMC5702122.1.xml -/

noncomputable def residual (D v Gt Gxx : ℝ) := (1+v)*Gt-D*Gxx

theorem nonvacuous : residual 1 1 (-1/2) (-1/2) = -1/2 := by norm_num [residual]

end BioProblems.Statements.HalfLinePenetration
