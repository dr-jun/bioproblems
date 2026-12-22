import Mathlib

namespace BioProblems.Statements.NanogCanonical

/- 1010.3268 · Canonical correlation analysis, 14 acetylation coordinates, one RNA variable · https://arxiv.org/src/1010.3268 -/
noncomputable def corrSq (x y u v : ℝ) :=
  (u*x+v*y)^2 / ((x^2+y^2)*(u^2+v^2))
theorem nonvacuous : corrSq 1 (-1) 1 (-1) = 1 ∧ corrSq 1 1 1 (-1) = 0 := by
  norm_num [corrSq]

end BioProblems.Statements.NanogCanonical
