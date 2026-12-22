import Mathlib

namespace BioProblems.Statements.MyelomaSparseFit

/- PMC4539608 · Model optimization, Eqs. (1)–(3) and interaction graphs · https://pmc.ncbi.nlm.nih.gov/articles/PMC4539608/ -/
noncomputable def score (a y b : ℝ) := a+b*y
theorem nonvacuous : (-1/42:ℝ) < -1/46 ∧ (-1/45:ℝ) < -1/46 ∧ (-1/46:ℝ) < 0 := by norm_num

end BioProblems.Statements.MyelomaSparseFit
