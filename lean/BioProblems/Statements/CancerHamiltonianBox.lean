import Mathlib

namespace BioProblems.Statements.CancerHamiltonianBox

/- arXiv 2609.11197, state and cost equations, mutation matrix, Algorithms 1–2, Hamiltonian verification and numerical examples · https://arxiv.org/abs/2609.11197 -/
noncomputable def cost (g a u : ℝ) := g*u-a*u/(1+u)
theorem nonvacuous : cost 1 1 0=0 := by norm_num [cost]

end BioProblems.Statements.CancerHamiltonianBox
