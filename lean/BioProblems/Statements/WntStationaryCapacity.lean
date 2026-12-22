import Mathlib

namespace BioProblems.Statements.WntStationaryCapacity

/- PMC8341982 · Mathematical model, Eqs. (6a)–(18), Tables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8341982/ -/
noncomputable def stationary (b l f h t a : ℝ) : Prop :=
  b-l-f-t=0 ∧ -f-h=0 ∧ f=0 ∧ h=0 ∧ t-a=0 ∧ -a=0 ∧ a=0
theorem nonvacuous : stationary 1 1 0 0 0 0 := by norm_num [stationary]

end BioProblems.Statements.WntStationaryCapacity
