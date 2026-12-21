import Mathlib

namespace BioProblems.Statements.TumourModeDecay

/- CH-study, initial data-con, main thm B1–B5, CH-H-com20 and M-def · https://arxiv.org/abs/2009.10423 -/
noncomputable def mode (l k : ℝ) := l*(1-k/(1+l))
theorem nonvacuous : mode 1 1 = 1/2 := by norm_num [mode]

end BioProblems.Statements.TumourModeDecay
