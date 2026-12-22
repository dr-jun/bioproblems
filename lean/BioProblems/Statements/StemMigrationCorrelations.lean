import Mathlib

namespace BioProblems.Statements.StemMigrationCorrelations

/- PMC6130871 · Methods, MSD and speed Eqs. (1)–(4), Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6130871/ -/
noncomputable def ms (c : ℕ → ℝ) (n : ℕ) :=
  (n:ℝ)*c 0 + 2*∑ i ∈ Finset.range n, ((n:ℝ)-i-1)*c (i+1)
theorem nonvacuous : ms (fun _ => 1) 2=4 ∧ ms (fun _ => 1) 1=1 := by
  norm_num [ms,Finset.sum_range_succ]

end BioProblems.Statements.StemMigrationCorrelations
