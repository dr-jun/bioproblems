import Mathlib

namespace BioProblems.Statements.BclFateFolds

/- PMC12717186, Eqs. 2–9, Fig. 2 and Tables 1 and 2 · https://doi.org/10.1038/s41540-025-00615-w -/
noncomputable def reduced (t y : ℝ) :=
  let h := 1+y^2
  let k := t+h^2
  (y*k-40*h^2)*((h*k)^2+(450*t*h+45*k)^2)-400*k*(h*k)^2
theorem nonvacuous : reduced (400^2) 0 < 0 := by norm_num [reduced]

end BioProblems.Statements.BclFateFolds
