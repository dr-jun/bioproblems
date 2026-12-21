import BioProblems.Statements.ReprogramProjection
open BioProblems.Statements.ReprogramProjection

namespace BioProblems.Proofs.ReprogramProjection

/- Figures 1E–G, SI Cellular Identity Landscape, eq:heat-bath · https://arxiv.org/abs/1505.03889 -/
theorem solution_line (x y z : ℝ) :
    (coords x y z).1+(coords x y z).2 = x := by simp only [coords]; ring
theorem solution_fibres :
    coords 1 1 (-1) = coords 1 (-1) 1 ∧ coords (-1) 1 1 = (0,-1) := by
  norm_num [coords]

end BioProblems.Proofs.ReprogramProjection
