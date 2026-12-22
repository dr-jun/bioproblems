import Mathlib

namespace BioProblems.Statements.SebaceousClones

/- PMC6978139 · Figs. 2–5, Supplementary Theory §§1.1–1.6 (1)–(3), 2.1, 3.1 -/
noncomputable def jump (p x y : ℝ) := p*x^2 + (1-p)*y
theorem nonvacuous : (0:ℝ) < 0.79 ∧ (0.79:ℝ) < 1 ∧ jump 0.79 1 1 = 1 := by
  norm_num [jump]

end BioProblems.Statements.SebaceousClones
