import Mathlib

namespace BioProblems.Statements.ConditionalCycleToxicity

/- PMC8133771 · §2, equations (1)–(9), (10)–(11) and trial example · https://pmc.ncbi.nlm.nih.gov/articles/PMC8133771/ -/
noncomputable def prob (z : ℝ) := 1-Real.exp (-z)
noncomputable def survive (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => survive p n * (1-p n)
noncomputable def first (p : ℕ → ℝ) (j : ℕ) := survive p j*p j
theorem nonvacuous : prob 0 = 0 ∧ 0 < prob 1 ∧ prob 1 < 1 := by
  norm_num [prob,Real.exp_pos,Real.exp_lt_one_iff]

end BioProblems.Statements.ConditionalCycleToxicity
