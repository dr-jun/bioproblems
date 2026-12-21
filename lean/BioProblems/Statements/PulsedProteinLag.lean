import Mathlib

namespace BioProblems.Statements.PulsedProteinLag

/- PMC12312522 · Eqs. 1–18, 21–36 and MDM2 example · https://pmc.ncbi.nlm.nih.gov/articles/PMC12312522/ -/
/-- α=log 2, μ=2 log 2, duration 1, period 2, unit drive.
The independent variable y is exp(-α t) from the current switch. -/
noncomputable def up (y : ℝ) := 1 - (4/3)*y + (4/5)*y^2
noncomputable def down (y : ℝ) := 1 - up y

theorem nonvacuous : ∃ y : ℝ, 1/2 < y ∧ y < 1 ∧ up y = 4/9 ∧ down y = 5/9 := by
  exact ⟨5/6,by norm_num [up,down]⟩

end BioProblems.Statements.PulsedProteinLag
