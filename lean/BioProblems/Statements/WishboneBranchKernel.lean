import Mathlib

namespace BioProblems.Statements.WishboneBranchKernel

/- PMC4900897, Online Methods, Eqs. (1)–(14), lymphoid progenitor example · https://pmc.ncbi.nlm.nih.gov/articles/PMC4900897/ -/
noncomputable def branchResidual (x y d : ℝ) := abs (d - abs (y-x))
theorem nonvacuous : branchResidual 1 3 4=2 := by norm_num [branchResidual]

end BioProblems.Statements.WishboneBranchKernel
