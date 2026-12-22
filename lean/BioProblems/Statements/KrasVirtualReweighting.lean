import Mathlib

namespace BioProblems.Statements.KrasVirtualReweighting

/- PMC8376128 · Methods, pharmacokinetics and RAS cycling, virtual population PW, Table 3 and Fig. 6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8376128/ -/
noncomputable def pw (a b : ℝ) := a/b
noncomputable def hit (k drug free volume : ℝ) := k*drug*free/volume
theorem nonvacuous : pw (227/1000) (335/1000)=227/335 ∧ hit 2 3 (1/2) 1=3 := by
  norm_num [pw,hit]

end BioProblems.Statements.KrasVirtualReweighting
