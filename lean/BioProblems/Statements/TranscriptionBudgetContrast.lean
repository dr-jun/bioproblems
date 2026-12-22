import Mathlib

namespace BioProblems.Statements.TranscriptionBudgetContrast

/- PMC13713664 · Methods Eqs. (1)–(8), TCI, BCI, CAP, Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13713664/ -/
noncomputable def cost (e z k : ℝ) := 46*e + 2.17*k*z
noncomputable def mix (w x y : ℝ) := (1-w)*x+w*y
theorem nonvacuous : ∃ w p q : ℝ, 0 < w ∧ w < 1 ∧ 0 < p ∧ p < q ∧
    mix w p q = 2 := ⟨1/2,1,3,by norm_num [mix]⟩

end BioProblems.Statements.TranscriptionBudgetContrast
