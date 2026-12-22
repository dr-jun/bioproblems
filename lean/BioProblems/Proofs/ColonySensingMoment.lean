import BioProblems.Statements.ColonySensingMoment
open BioProblems.Statements.ColonySensingMoment

namespace BioProblems.Proofs.ColonySensingMoment

/- PMC8315487 · Eqs. (1)–(9), simulations and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8315487/ -/
theorem solution_opposites (a b x r : ℝ) :
    radial a b x r = a*x*r^2 := by
  unfold radial
  ring

theorem solution_pair (x y c f : ℝ) :
    f*(x-y)+f*(y-x)=0 ∧
    (x-c)*f*(x-y)+(y-c)*f*(y-x) = f*(x-y)^2 := by
  constructor <;> ring

theorem solution_spread (x y r : ℝ) :
    (x+r)^2+(x-r)^2-2*x^2 = 2*r^2 ∧
    (x+r)*(y-r)+(x-r)*(y+r)-2*x*y = -2*r^2 := by
  constructor <;> ring

theorem solution_partition (a b c d u v : ℝ) :
    (a+u)*(b+v)+(a-u)*(b-v)-2*a*b = 2*u*v ∧
    (a+u-c)^2+(a-u-c)^2+(b+v-d)^2+(b-v-d)^2 =
      2*((a-c)^2+(b-d)^2)+2*(u^2+v^2) := by
  constructor <;> ring

theorem solution_radius_sign (a x r R : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hr : 0 ≤ r) (hR : r < R) :
    radial a 0 x r < radial a 0 x R := by
  rw [solution_opposites, solution_opposites]
  exact mul_lt_mul_of_pos_left (by nlinarith) (mul_pos ha hx)

end BioProblems.Proofs.ColonySensingMoment
