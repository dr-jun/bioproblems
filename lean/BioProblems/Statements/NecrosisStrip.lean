import Mathlib

namespace BioProblems.Statements.NecrosisStrip

/- stationary, condition1, condc, linstat, thm_main and Outlook · https://arxiv.org/abs/1104.2445 -/
def mode (a b c d u v : ℝ) := a*u+b*v=0 ∧ c*u+d*v=0

theorem nonvacuous : mode 1 2 2 4 2 (-1) := by norm_num [mode]

end BioProblems.Statements.NecrosisStrip
