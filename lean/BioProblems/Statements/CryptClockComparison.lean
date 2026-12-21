import Mathlib

namespace BioProblems.Statements.CryptClockComparison

/- PMC5330541, Eq. 13, Table 3 and Figs. 5–7, crypt clonal comparison · https://doi.org/10.1371/journal.pcbi.1005387 -/
noncomputable def clock (n : ℕ) (a w : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ Finset.range n, if r ≤ a i then w i else 0
theorem nonvacuous : clock 1 (fun _ => 1/2) (fun _ => 2) (1/2) = 2 := by
  norm_num [clock]

end BioProblems.Statements.CryptClockComparison
