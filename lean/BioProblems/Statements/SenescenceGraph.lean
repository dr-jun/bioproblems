import Mathlib

namespace BioProblems.Statements.SenescenceGraph

/- 2406.13889 · Fisher criterion, mutual information, supervised adjacency and eigenvector centrality · https://arxiv.org/src/2406.13889 -/
noncomputable def kernelScore (n : ℕ) (f m x : Fin n → ℝ) (i : Fin n) :=
  ∑ j, f i*m j*x j
theorem nonvacuous : kernelScore 2 ![9/2,8] ![1,1] ![1,0] 0 = 9/2 := by
  norm_num [kernelScore,Fin.sum_univ_two]

end BioProblems.Statements.SenescenceGraph
