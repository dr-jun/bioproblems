import Mathlib

namespace BioProblems.Statements.UnequalSharingRoots

/- arXiv:2001.11618v1 · Replicator equations and simplified public goods model fit-exsi and fit+exsi · https://arxiv.org/abs/2001.11618v1 -/
noncomputable def gain (a b x : ℝ) := a*x/(1+a*x)-b*x/(1+b*x)
theorem nonvacuous : gain 4 1 (1/2) = 1/3 := by norm_num [gain]

end BioProblems.Statements.UnequalSharingRoots
