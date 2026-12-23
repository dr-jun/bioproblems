import Mathlib

namespace BioProblems.Statements.OmalizumabBreakEven

/- PMC12285021 · UAS7 Markov model, economic evaluation, Table 3, Figs 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12285021/ -/
def feasible (c q : ℝ) : Prop :=
  25202.645 ≤ c ∧ c ≤ 25202.655 ∧ 0.155 ≤ q ∧ q ≤ 0.165
theorem nonvacuous : feasible 25202.648 (25202.648/160411.52) := by norm_num [feasible]

end BioProblems.Statements.OmalizumabBreakEven
