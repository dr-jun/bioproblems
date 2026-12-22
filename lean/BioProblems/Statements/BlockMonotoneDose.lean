import Mathlib

namespace BioProblems.Statements.BlockMonotoneDose

/- PMC13493499 · Primary outcome, Statistical analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13493499/ -/
noncomputable def loss (a b c d e : ℝ) :=
  a^2+3*b^2+17*(1-c)^2+2*c^2+24*(1-d)^2+d^2+4*(1-e)^2

def ordered (a b c d e : ℝ) : Prop := 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ 1

noncomputable def grid : ℕ → ℝ := fun j =>
  if j=10 then 0 else if j=15 then 0 else if j=20 then 17/19 else if j=25 then 24/25 else 1

def tested (j : ℕ) : Prop := j=10 ∨ j=15 ∨ j=20 ∨ j=25 ∨ j=30

theorem nonvacuous : ordered 0 0 (17/19) (24/25) 1 := by norm_num [ordered]

end BioProblems.Statements.BlockMonotoneDose
