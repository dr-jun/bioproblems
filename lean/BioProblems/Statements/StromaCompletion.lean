import Mathlib

namespace BioProblems.Statements.StromaCompletion

/- PMC2731225 · Data processing and cross-validation, equation images e007, e009, e016–e019, Fig. 3 -/
noncomputable def held (u : ℝ) := u-1/u
noncomputable def updated (u : ℝ) := u^2/(u+1/u)
noncomputable def topRoot (x : ℝ) := (x + Real.sqrt (x^2+4))/2
noncomputable def iteration (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => updated (topRoot (iteration x n))

theorem nonvacuous : held 2 = 3/2 ∧ updated 2 = 8/5 := by norm_num [held,updated]

end BioProblems.Statements.StromaCompletion
