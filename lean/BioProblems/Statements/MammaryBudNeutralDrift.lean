import Mathlib

namespace BioProblems.Statements.MammaryBudNeutralDrift

/- PMC6097610 · Long-term equipotency due to MaSC mixing, Figs. 1, 4–5 and Extended Data Figs. 2c, 6, 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6097610/ -/
def offspring (q z : ℝ) := q + (1-q)*z^2

theorem nonvacuous : ∃ q z : ℝ, 0 < q ∧ q < 1 ∧ 0 < z ∧ z < 1 ∧
    z = offspring q z := by
  exact ⟨1/3, 1/2, by norm_num [offspring]⟩

end BioProblems.Statements.MammaryBudNeutralDrift
