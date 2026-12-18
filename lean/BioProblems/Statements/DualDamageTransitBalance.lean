import Mathlib

namespace BioProblems.Statements.DualDamageTransitBalance

noncomputable section

/- PMC3718992 Eqs. 1–3 and Equa. A,B = k₂ c for the two agents.
Each row or column has three internal arrivals and a terminal exit. -/
def chain (a k x y z w : ℝ) := (a*x-k*y)+(k*y-k*z)+(k*z-k*w)
def off (a b u v : ℝ) := a*u + b*v
-- x = x₀₀, h = γ cₐ cᵦ, u = ∑ⱼ>₀ x₀ⱼ, v = ∑ᵢ>₀ xᵢ₀.
-- f = proliferation, e = sum of all terminal exits.
def printed (f e a b h x u v : ℝ) :=
  (f-(a+b+h*x)*x) + (a*(x+u)+b*(x+v)-e) + h*x

def repaired (f e a b h x u v : ℝ) :=
  (f-(a+b+h)*x) + (a*(x+u)+b*(x+v)-e-off a b u v) + h*x

theorem nonvacuous : chain 1 2 3 2 1 1 = 1 ∧ repaired 4 2 1 2 3 2 1 1 = 2 := by
  norm_num [chain, repaired, off]

end

end BioProblems.Statements.DualDamageTransitBalance
