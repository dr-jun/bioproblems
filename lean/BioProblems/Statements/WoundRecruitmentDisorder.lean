import Mathlib

namespace BioProblems.Statements.WoundRecruitmentDisorder

/- arXiv:2612.04339 · 1D 3-Spring Model, Recruitment threshold to first-neighbor cells, Disorder, Figs. 2–4 · https://arxiv.org/abs/2612.04339 -/
noncomputable def shift (g x : ℝ) := g*x/(3+2*g)
theorem nonvacuous : shift 1 1=1/5 := by norm_num [shift]

end BioProblems.Statements.WoundRecruitmentDisorder
