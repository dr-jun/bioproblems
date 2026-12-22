import Mathlib

namespace BioProblems.Statements.P53RecoveryHopf

/- PMC8687347 · Table 1, Eqs. (1)–(15), Figs. 11–13, Hopf bifurcation · https://pmc.ncbi.nlm.nih.gov/articles/PMC8687347/ -/
noncomputable def steady (p g : ℝ) :=
  11*5000*7*p^3-100*(1000-p/10)*g*(7211+g+5000*p)
noncomputable def delta3 (a b c d : ℝ) := a*b*c-c^2-a^2*d
noncomputable def change (A B n : ℝ) := -A+B*n

theorem nonvacuous : steady 16 (1/5) < 0 ∧ 0 < steady 23 (19/50) := by
  norm_num [steady]

end BioProblems.Statements.P53RecoveryHopf
