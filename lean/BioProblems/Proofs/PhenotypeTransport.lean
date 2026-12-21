import BioProblems.Statements.PhenotypeTransport
open BioProblems.Statements.PhenotypeTransport

namespace BioProblems.Proofs.PhenotypeTransport

/- advection-selection-mutation, eq f_S, advection-selection-mutation_re and entropy-dependent equation · https://arxiv.org/abs/2309.09569 -/
theorem solution_normalized (m r p d avg flow gain : ℝ) :
    flow+(r-d*m)*p*m+gain-r*p*m-p*m*(avg-d*m) = flow+gain-p*m*avg := by ring
theorem solution_rescale (J k u : ℝ) : (J*k)*push J u = J^2*k*u := by
  unfold push
  ring
theorem solution_wrong_density : (6:ℝ)*2 ≠ 6 * push 6 2 := by norm_num [push]

end BioProblems.Proofs.PhenotypeTransport
