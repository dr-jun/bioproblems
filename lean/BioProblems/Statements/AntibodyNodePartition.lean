import Mathlib

namespace BioProblems.Statements.AntibodyNodePartition

/- PMC9036243, Appendix A Eqs. (A1)–(A15) and SUV · https://pmc.ncbi.nlm.nih.gov/articles/PMC9036243/ -/
noncomputable def balance (c r k f : ℝ) := f^2+(r+k-c)*f-c*k
theorem nonvacuous : balance 2 2 1 1=0 := by norm_num [balance]

end BioProblems.Statements.AntibodyNodePartition
