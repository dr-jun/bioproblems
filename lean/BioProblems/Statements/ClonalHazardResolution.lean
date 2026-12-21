import Mathlib

namespace BioProblems.Statements.ClonalHazardResolution

/- PMC5367820, Eqs 1–4 and 8–14, Figs 2–3 · https://doi.org/10.1371/journal.pcbi.1005431 -/
def jet (a g b N : ℝ) := (N*b*a,N*b*a*g,N*b*a*(g^2-2*a-3*b*a))
theorem nonvacuous : jet 1 1 1 1 = (1,1,-4) := by norm_num [jet]

end BioProblems.Statements.ClonalHazardResolution
