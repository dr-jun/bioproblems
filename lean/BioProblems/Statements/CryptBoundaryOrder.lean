import Mathlib

namespace BioProblems.Statements.CryptBoundaryOrder

/- PMC3771985 · Eqs. (1)–(3), (9), Figs. 4–5 and sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC3771985/ -/
noncomputable def order (n : ℕ) (p : Fin n → ℝ) := (∑ i, p i)/(n:ℝ)
theorem nonvacuous : order 2 (fun i => if i.val=0 then 1/2 else 1) = 3/4 := by
  norm_num [order,Fin.sum_univ_two]

end BioProblems.Statements.CryptBoundaryOrder
