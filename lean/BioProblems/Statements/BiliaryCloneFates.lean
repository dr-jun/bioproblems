import Mathlib

namespace BioProblems.Statements.BiliaryCloneFates

/- PMC4951195 · Figs. 4, 6 and 7a–f, Modeling and parameters · https://pmc.ncbi.nlm.nih.gov/articles/PMC4951195/ -/
noncomputable def offspring (m r s x y : ℝ) : ℝ :=
  (1-m)*x + m*(r*(1+s)*x^2+(1-2*r)*x*y+r*(1-s)*y^2)

noncomputable def mix (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a^n + b*mix a b n

theorem nonvacuous : offspring (7/40) (3/20) (3/50) 1 1 = 1 := by norm_num [offspring]

end BioProblems.Statements.BiliaryCloneFates
