import BioProblems.Statements.StromalSynchrony
open BioProblems.Statements.StromalSynchrony

namespace BioProblems.Proofs.StromalSynchrony

/- eqs tonga, cip, zumpa and dinamite, Branching process models and correlations · https://arxiv.org/abs/2504.21818 -/
theorem solution_transform (m y f : ℝ) (h : 1-m*y ≠ 0) :
    renewal m y f ↔ f = (1-y)/(1-m*y) := by
  rw [eq_div_iff h]
  unfold renewal
  constructor <;> intro h1 <;> nlinarith
theorem solution_critical : (2:ℝ)*(1/2)-1 = 0 ∧ (2-1:ℝ)*(1/2) ≠ 0 := by norm_num
theorem solution_critical_step (a m z u : ℝ) (h : m*a=1)
    (hz : z*(1+u)=u) : renewal m (a*z) (1+(1-a)*u) := by
  unfold renewal
  linear_combination -z*(1+(1-a)*u)*h - (1-a)*hz
theorem solution_variance (m s c : ℝ) :
    2*(m^2+s)-2*(m^2+c) = 2*(s-c) := by ring

end BioProblems.Proofs.StromalSynchrony
