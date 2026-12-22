import Mathlib

namespace BioProblems.Statements.NuclearExchangeBalances

/- PMC9578710 · PDE model equations, alternative model, boundary conditions and Figs. 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9578710/ -/
def balanced (s i e d v k h a b : ℝ) : Prop :=
  s-i=0 ∧ e-d*v=0 ∧ i-k*a+h*b=0 ∧ k*a-h*b-e=0
theorem nonvacuous : balanced 1 1 1 1 1 2 1 1 1 := by norm_num [balanced]

end BioProblems.Statements.NuclearExchangeBalances
