import Mathlib

namespace BioProblems.Statements.DermalDCGate

/- PMC6643141 · Mathematical model and Model parameters, Eqs 1–5 · https://pmc-oa-opendata.s3.amazonaws.com/PMC6643141.1/PMC6643141.1.xml -/
noncomputable def rate (r d x y k : ℝ) := (1-r)*k*x-d*y
noncomputable def gate (y cap free limited k : ℝ) : Prop :=
  (y < cap ∧ k = free) ∨ (y < cap ∧ k = limited)
theorem nonvacuous : gate 1 2 1 (1/2) 1 ∧ gate 1 2 1 (1/2) (1/2) := by
  norm_num [gate]

end BioProblems.Statements.DermalDCGate
