import Mathlib

namespace BioProblems.Statements.OrganoidRadial

/- 2407.06295 · Balancing cell types and spatially uniform growth, division probability and CV loss · https://arxiv.org/src/2407.06295 -/
noncomputable def spread (n : ℕ) (d : Fin n → ℝ) (m : ℝ) :=
  ∑ i, (d i - m)^2
theorem nonvacuous : spread 2 (fun _ => 2) 2 = 0 := by simp [spread]

end BioProblems.Statements.OrganoidRadial
