import Mathlib

namespace BioProblems.Statements.VulvaCusp

/- PMC8195438 · Fig 2, Eqs 1–10, binary flip with cusp · https://pmc-oa-opendata.s3.amazonaws.com/PMC8195438.1/PMC8195438.1.xml -/
noncomputable def fold (m c y : ℝ) := -y*((y-m)^2+c)
noncomputable def foldSlope (m c y : ℝ) := -((y-m)^2+c)-2*y*(y-m)
noncomputable def cusp (a b x : ℝ) := -4*x^3-2*a*x-b
theorem nonvacuous : fold 3 (-4) 5 = 0 ∧ cusp (-2) 0 1 = 0 := by
  norm_num [fold, cusp]

end BioProblems.Statements.VulvaCusp
