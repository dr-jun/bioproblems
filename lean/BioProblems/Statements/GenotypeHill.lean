import Mathlib

namespace BioProblems.Statements.GenotypeHill

/- PMC6156797 · Pharmacodynamic model (1)–(6), DICE and Tables 1–4 -/
noncomputable def hillInv (a w r : ℝ) (i : ℕ) := a+w*r^i
theorem nonvacuous : hillInv 1 2 (1/2) 0=3 ∧ hillInv 1 2 (1/2) 1=2 := by
  norm_num [hillInv]

end BioProblems.Statements.GenotypeHill
