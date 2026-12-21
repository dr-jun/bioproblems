import Mathlib

namespace BioProblems.Statements.PortalPathCount

/- PMC4489575, Eqs. 12–13, 15–22, 25–29, random walks · https://doi.org/10.1371/journal.pone.0130366 -/
noncomputable def path (q : ℝ) (n : ℕ) := q^n
theorem nonvacuous : path (1/360) 1=1/360 := by norm_num [path]

end BioProblems.Statements.PortalPathCount
