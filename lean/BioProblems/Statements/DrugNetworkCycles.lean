import Mathlib

namespace BioProblems.Statements.DrugNetworkCycles

/- PMC4049370 · Methods (1a)–(3), design detachment (4)–(5), Tables 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4049370/ -/
noncomputable def contrast (f : ℕ → ℝ) (i j : ℕ) := f j - f i
noncomputable def loss (w y a : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, w i*(y i-a i)^2

theorem nonvacuous : contrast (fun i => (i:ℝ)^2) 0 2 = 4 ∧
    loss (fun _ => 1) (fun _ => 1) (fun _ => 0) 2 = 2 := by
  norm_num [contrast,loss,Finset.sum_range_succ]

end BioProblems.Statements.DrugNetworkCycles
