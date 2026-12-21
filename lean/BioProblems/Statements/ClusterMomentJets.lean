import Mathlib

namespace BioProblems.Statements.ClusterMomentJets

/- eqn:generalode, eqn:IC, eqn:total_cells_final and Parameter estimation · https://arxiv.org/abs/2604.24673 -/
noncomputable def early (n b p v : ℝ) :=
  (-b*n^2/2,p*n,b^2*n^3/2+v*(b*n^2/2+p*n))
theorem nonvacuous : early 1 2 1 1 = (-1,1,4) := by norm_num [early]

end BioProblems.Statements.ClusterMomentJets
