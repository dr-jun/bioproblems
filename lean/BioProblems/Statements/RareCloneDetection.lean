import Mathlib

namespace BioProblems.Statements.RareCloneDetection

/- PMC4589505 · Diversity index calculation, Analysis of changes in diversity and Inferring temporal ordering · https://pmc.ncbi.nlm.nih.gov/articles/PMC4589505/ -/
noncomputable def miss (p : ℝ) (n : ℕ) := (1-p)^n
theorem nonvacuous : miss (1/10) 2 = 81/100 ∧ miss 0 100 = 1 := by
  norm_num [miss]

end BioProblems.Statements.RareCloneDetection
