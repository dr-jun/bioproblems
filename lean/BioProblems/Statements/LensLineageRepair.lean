import Mathlib

namespace BioProblems.Statements.LensLineageRepair

/- PMC6707595, (1)–(7), lineage model and repair · https://pmc.ncbi.nlm.nih.gov/articles/PMC6707595/ -/
def progenitors (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*progenitors s n+s
theorem nonvacuous : progenitors 2 2=6 := by decide

end BioProblems.Statements.LensLineageRepair
