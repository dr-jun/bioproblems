import Mathlib

namespace BioProblems.Statements.ReprogramProjection

/- Figures 1E–G, SI Cellular Identity Landscape, eq:heat-bath · https://arxiv.org/abs/1505.03889 -/
noncomputable def coords (x y z : ℝ) := ((2*x+y+z)/4,(2*x-y-z)/4)
theorem nonvacuous : coords 1 1 1 = (1,0) ∧ coords 1 (-1) (-1) = (0,1) := by
  norm_num [coords]

end BioProblems.Statements.ReprogramProjection
