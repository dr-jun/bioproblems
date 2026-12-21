import Mathlib

namespace BioProblems.Statements.CancerRouteFlux

/- arXiv:1808.04073 · Quick guide to equations and assumptions, Results transition paths and flux paragraphs · https://arxiv.org/abs/1808.04073 -/
noncomputable def weight (a b c : ℝ) := a/(a+b+c)
theorem nonvacuous : Nat.choose 3 2=3 := by norm_num [Nat.choose]

end BioProblems.Statements.CancerRouteFlux
