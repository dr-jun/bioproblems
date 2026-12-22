import Mathlib

namespace BioProblems.Statements.OrdinalTrialReversal

/- arXiv:1611.06851v1 · IRT ratios, eta decomposition, reversibility and Table 1 · https://arxiv.org/abs/1611.06851v1 -/
noncomputable def lastProb (x : ℝ) := x^2/(1+x)^2
noncomputable def reverseOdds (x : ℝ) := lastProb x/(1-lastProb x)
theorem nonvacuous : reverseOdds 1 = 1/3 ∧ reverseOdds 2 = 4/5 := by
  norm_num [reverseOdds,lastProb]

end BioProblems.Statements.OrdinalTrialReversal
