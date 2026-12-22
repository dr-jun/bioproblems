import Mathlib

namespace BioProblems.Statements.TransdermalExposure

/- PMC7724925 · Pharmacokinetic Analysis, Tables 1–2 and trial endpoints -/
noncomputable def auc (A B a b : ℝ) := A/a+B/b
noncomputable def mrt (A B a b : ℝ) := (A/a^2+B/b^2)/auc A B a b
theorem nonvacuous : 1/2 < mrt 1 1 2 1 ∧ mrt 1 1 2 1 < 1 := by
  norm_num [mrt,auc]

end BioProblems.Statements.TransdermalExposure
