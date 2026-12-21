import Mathlib

namespace BioProblems.Statements.HepaticFractionChoice

/- PMC8058965, Calculated values, Table 1, Fig 1a, recommendations for 3–5 fractions · https://doi.org/10.1186/s13014-021-01778-6 -/
noncomputable def bed (d n : ℝ) : ℝ := d*n*(1+d/10)
noncomputable def eqd (d n : ℝ) : ℝ := d*n*((10+d)/12)
noncomputable def survival (w p u : ℝ) : ℝ := w*p+(1-w)*u

theorem nonvacuous : bed 14 3 = 504/5 ∧ eqd 14 3 = 84 := by norm_num [bed, eqd]

end BioProblems.Statements.HepaticFractionChoice
