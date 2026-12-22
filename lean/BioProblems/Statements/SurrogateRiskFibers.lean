import Mathlib

namespace BioProblems.Statements.SurrogateRiskFibers

/- PMC3597127 · §§2–3 Eqs. (4)–(9), Props. 1–3, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3597127/ -/
/-- Column masses: total, treated events, joint survivors, placebo escapes,
    treated events among joint survivors. -/
def feasible (m t a c b : ℝ) : Prop :=
  0 < a ∧ a ≤ m ∧ 0 ≤ c ∧ c ≤ a ∧ 0 ≤ b ∧ b ≤ a ∧ b ≤ t ∧ t-b ≤ m-a
noncomputable def placeboRisk (a c : ℝ) := (a-c)/a

theorem nonvacuous : feasible 6 3 3 2 1 ∧ feasible 6 3 5 2 2 := by
  norm_num [feasible]

end BioProblems.Statements.SurrogateRiskFibers
