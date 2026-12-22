import Mathlib

namespace BioProblems.Statements.IgGInverseClock

/- PMC5355465, Eqs. (1)–(27), sections 2.2–3.3, Figs. 6 and 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5355465/ -/
noncomputable def poly (a b c u : ℝ) := u^2-(a+b+c)*u+a*c
noncomputable def net (c k v x : ℝ) := c-v/(k+x)
theorem nonvacuous : net 3 1 2 1=2 := by norm_num [net]

end BioProblems.Statements.IgGInverseClock
