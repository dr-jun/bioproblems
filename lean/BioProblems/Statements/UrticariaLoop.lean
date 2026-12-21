import Mathlib

namespace BioProblems.Statements.UrticariaLoop

/- PMC10696082, Eqs 4–13 and Figs. 1–3 · https://doi.org/10.1038/s43856-023-00404-8 -/
noncomputable def gain (c b x : ℝ) := c*b-c*x^2-2*x^3
theorem nonvacuous : gain 1 3 1 = 0 := by norm_num [gain]

end BioProblems.Statements.UrticariaLoop
