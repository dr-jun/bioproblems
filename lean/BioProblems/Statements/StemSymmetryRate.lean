import Mathlib

namespace BioProblems.Statements.StemSymmetryRate

/- Tunneling rates, rate, Y1–Y2, stem_no, eq:opt1, eq:opt, P2new and eqy1
   https://arxiv.org/src/1305.0100 -/

noncomputable def ta (r a L y : ℝ) := r*a*y^2 + L*(1-y) - r*y
noncomputable def stem (a s y z : ℝ) := a*(z*y+s*(z-y)^2/2)-z
noncomputable def flux (L y z : ℝ) := (1-1/L)*(1-z)+(1+1/L)*(1-y)

theorem nonvacuous : ta 3 (3/4) 3 (2/3) = 0 ∧ stem (3/4) 0 (2/3) 0 = 0 := by
  norm_num [ta, stem]

end BioProblems.Statements.StemSymmetryRate
