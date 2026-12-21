import Mathlib

namespace BioProblems.Statements.HubDensity

/- Methods equations 1–15, especially 9 and 11–15 · https://doi.org/10.1038/s41588-022-01177-x -/
def drift (s z : ℝ) := (s-1)*(1-z)*z

theorem nonvacuous : 0 < drift 2 (1/2) := by norm_num [drift]

end BioProblems.Statements.HubDensity
