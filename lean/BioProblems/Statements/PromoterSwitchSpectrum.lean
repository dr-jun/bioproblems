import Mathlib

namespace BioProblems.Statements.PromoterSwitchSpectrum

noncomputable section

/-! Andrecut, arXiv:1304.2054, 2-dimensional deterministic switch.
u=a₁ and v=a₂ below are coefficients in the displayed ODE, not
microscopic dissociation constants. g=a₃, c=α. -/
def rate (c u v g x y : ℝ) := c*x*(g/(u*x+v*y+1)-1)
def common (c g : ℝ) := -c*(g-1)/g
def contrast (c u v g : ℝ) := -c*(g-1)*(u-v)/(g*(u+v))
def invasion (c u v g : ℝ) := -c*(g-1)*(v-u)/(u+v*(g-1))
def entry (c u v g : ℝ) := -c*(g-1)*u/(g*(u+v))

def TargetRatio : Prop :=
  ∀ c u v g : ℝ, 0 < c → 0 < u → 0 < v → 1 < g →
    (contrast c u v g < 0 ↔ 1 < u/v) ∧ (invasion c u v g < 0 ↔ u/v < 1)

theorem nonvacuous :
    rate 2 1 2 4 1 1 = 0 ∧ rate 2 1 2 4 3 0 = 0 ∧ rate 2 1 2 4 0 3 = 0 := by
  norm_num [rate]

end

end BioProblems.Statements.PromoterSwitchSpectrum
