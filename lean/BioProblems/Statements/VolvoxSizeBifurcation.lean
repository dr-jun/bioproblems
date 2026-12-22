import Mathlib

namespace BioProblems.Statements.VolvoxSizeBifurcation

/- arXiv:2611.35435, Eq. full_system, parameter table, Results S is necessary for cell-fate bistability and Fig. 2 · https://arxiv.org/abs/2611.35435 -/
noncomputable def drive (s : ℝ) := 8*s^3/(1+8*s^3)
theorem nonvacuous : drive (1/2)=1/2 := by norm_num [drive]

end BioProblems.Statements.VolvoxSizeBifurcation
