import Mathlib

namespace BioProblems.Statements.NanogFoldWindow

/- PMC6389130, five-node model, first three stochastic equations, Fig. 2 and Fig. S2 · https://doi.org/10.1186/s12918-018-0552-3 -/
noncomputable def poly (d b a k x : ℝ) := d*x^3-(b+a)*x^2+d*k*x-b*k
theorem nonvacuous : poly 1 (6/11) (60/11) 11 1 = 0 := by norm_num [poly]

end BioProblems.Statements.NanogFoldWindow
