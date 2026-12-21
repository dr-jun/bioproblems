import Mathlib

namespace BioProblems.Statements.LogisticBinUncertainty

/- arXiv:2205.05189 · Direct estimation, tau-leaping-step, Error Analysis of the Direct Estimation Method, lines 891–1063 · https://arxiv.org/abs/2205.05189 -/
noncomputable def noise (p q : ℝ) := p*(1-p)+q*(1-q)
theorem nonvacuous : noise (1/4) (1/8)=19/64 := by norm_num [noise]

end BioProblems.Statements.LogisticBinUncertainty
