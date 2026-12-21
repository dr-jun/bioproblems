import Mathlib

namespace BioProblems.Statements.TumorHillPartition

/- PMC9729937 · Mathematical model of chemosensitive and chemoresistant populations, Fig. 4A–D · https://pmc.ncbi.nlm.nih.gov/articles/PMC9729937/ -/
noncomputable def gain (z : ℝ) (n : ℕ) := (1 + z/(n:ℝ)^2)^n
noncomputable def total (s r z : ℝ) (n : ℕ) := s/gain z n + r

theorem nonvacuous : ∃ z : ℝ, 0 < z ∧ total 1 1 z 2 < total 1 1 z 1 := by
  exact ⟨9,by norm_num [total,gain]⟩

end BioProblems.Statements.TumorHillPartition
