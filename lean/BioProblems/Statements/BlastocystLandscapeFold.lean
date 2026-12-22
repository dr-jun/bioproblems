import Mathlib

namespace BioProblems.Statements.BlastocystLandscapeFold

/- PMC11112346 · Eqs. 2–5, Fig. 2 and Figs. 3–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11112346/ -/
noncomputable def axisY (y u w k : ℝ) := 4*y^3-3*y^2+2*u*y+w*k
noncomputable def offY (y u w k c : ℝ) := axisY y u w k - c^2*y/2
noncomputable def detH (x y u c : ℝ) :=
  (12*x^2+2*c*y)*(12*y^2-6*y+2*u)-(2*c*x)^2

theorem nonvacuous : axisY 0 (-1) 1 0 = 0 := by norm_num [axisY]

end BioProblems.Statements.BlastocystLandscapeFold
