import Mathlib

namespace BioProblems.Statements.CancerLandscapeBalance

/- PMC7061528 · Master equation (1)–(6) and kinetic paths · https://pmc.ncbi.nlm.nih.gov/articles/PMC7061528/ -/
noncomputable def rhs {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (p : ι → ℝ)
    (i : ι) := ∑ j, M i j * p j
noncomputable def current (a b x y : ℝ) := a*x-b*y
theorem nonvacuous : current 2 1 (1/3) (2/3) = 0 ∧ current 2 1 1 0=2 := by
  norm_num [current]

end BioProblems.Statements.CancerLandscapeBalance
