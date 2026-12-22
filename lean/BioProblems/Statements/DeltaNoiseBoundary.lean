import Mathlib

namespace BioProblems.Statements.DeltaNoiseBoundary

/- arXiv:1503.01915v1 · Reduced model nd5–nd7, Fig. 2, stochastic forcing · https://arxiv.org/abs/1503.01915v1 -/
noncomputable def loop (t : ℝ) := 1+t+t^2+t^3+t^4
noncomputable def step (n d μ σ z : ℝ) := n+(μ*d-n)/100+σ*d*z/10

theorem nonvacuous : step 0 1 1 1 0 = 1/100 := by norm_num [step]

end BioProblems.Statements.DeltaNoiseBoundary
