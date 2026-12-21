import Mathlib

namespace BioProblems.Statements.ClonalClockShift

/- STAR Methods, driver evolution, Eqs. (1)–(8), CRR and COR
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8109274.1/PMC8109274.1.xml -/

noncomputable def arrival (H T R : ℝ) := if H ≤ T then H else T+(H-T)/R
noncomputable def risk (p q a : ℝ) := q/(1-q)*((a*(1-q)+(1-a)*(1-p))/(a*q+(1-a)*p))

theorem nonvacuous : arrival 80 60 2 = 70 ∧ arrival 60 80 2 = 60 := by
  norm_num [arrival]

end BioProblems.Statements.ClonalClockShift
