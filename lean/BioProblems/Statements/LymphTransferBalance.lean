import Mathlib

namespace BioProblems.Statements.LymphTransferBalance

/- PMC9851243 · MPET2 Eqs. (2)–(9), (12)–(21), flow sign and boundary data · https://pmc.ncbi.nlm.nih.gov/articles/PMC9851243/ -/
noncomputable def flux (z u v : ℝ) := (z*(u+v)+|z| *(u-v))/2
noncomputable def selector (z : ℝ) := (1+z/|z|)/2
theorem nonvacuous : flux (-1) 2 3 = -3 ∧ flux 1 2 3 = 2 := by norm_num [flux]

end BioProblems.Statements.LymphTransferBalance
