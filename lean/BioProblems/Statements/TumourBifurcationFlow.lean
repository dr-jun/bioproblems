import Mathlib

namespace BioProblems.Statements.TumourBifurcationFlow

/- PMC8636484, Eqs 1–6, Fig 1–2, simulation geometry · https://doi.org/10.1038/s41598-021-02482-x -/
def axial (a r y z : ℝ) := a*(r^2-y^2-z^2)
theorem nonvacuous : axial 1 1 0 0=1 := by norm_num [axial]

end BioProblems.Statements.TumourBifurcationFlow
