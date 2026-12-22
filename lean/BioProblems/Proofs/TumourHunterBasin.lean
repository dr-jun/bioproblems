import BioProblems.Statements.TumourHunterBasin
open BioProblems.Statements.TumourHunterBasin

namespace BioProblems.Proofs.TumourHunterBasin

/- PMC4897590, equations (1)–(24), Theorems 1–5, especially Theorem 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4897590/ -/
theorem solution_two_interiors : stationary (1/2) (5/2) (1/2) ∧ stationary 1 1 (3/4) :=
  ⟨nonvacuous, by norm_num [stationary]⟩

theorem solution_charpoly (z : ℝ) :
    (z+5/2)*(z*(z+4)+5/4)-1/2*(5/4*(z+4)-5/2*(2/3)) =
    z^3+13/2*z^2+85/8*z+35/24 := by ring

theorem solution_left_half_plane (x y : ℝ)
    (hr : x^3-3*x*y^2+13/2*(x^2-y^2)+85/8*x+35/24 = 0)
    (hi : y*(3*x^2-y^2+13*x+85/8) = 0) : x < 0 := by
  by_contra! h
  rcases mul_eq_zero.mp hi with hz | hz
  · subst y
    norm_num at hr
    linarith [sq_nonneg x, pow_nonneg h 3]
  · have he : y^2 = 3*x^2+13*x+85/8 := by linarith
    rw [he] at hr
    linarith [sq_nonneg x, pow_nonneg h 3]

theorem solution_global_obstruction (orbit : ℝ → ℝ)
    (hs : ∀ t, 0 ≤ t → orbit t = 1) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t, t ≥ t₀ → |orbit t - 1/2| < ε) := by
  intro h
  obtain ⟨t,h'⟩ := h (1/4) (by norm_num)
  specialize h' (max t 0) (le_max_left _ _)
  rw [hs _ (le_max_right _ _)] at h'
  norm_num at h'

theorem solution_entropy_derivative (a b c m n d u v w : ℝ) :
    u*(-a*u-v)+v*(b*w-c*u)+w*(-m*w-n*v+d*u) =
    -(a*u^2+m*w^2+(1+c)*u*v+(n-b)*v*w-d*u*w) := by ring

theorem solution_not_decreasing :
    -(((1:ℝ)+1/((3/5)*(1/2)))*(1/10)^2+(1+1/2)*(1/10)*(-1)) > 0 := by norm_num

theorem solution_boundary_rates (a b c s : ℝ) :
    a-2*a*((1+s)/2) = -a*s ∧ -b-c*((1+s)/2) = -(b+c/2*(1+s)) := by
  constructor <;> ring

theorem solution_rate_misprint :
    (-(2:ℝ)*Real.sqrt 3 ≠ -Real.sqrt 3) ∧
    -((1:ℝ)+1/2*(1+Real.sqrt 3)) ≠ -(1+4/2*(1+Real.sqrt 3)) := by
  constructor <;> linarith [Real.sqrt_pos.mpr (show (0:ℝ)<3 by norm_num)]

theorem solution_cubic_constant (A B t h r b c d e : ℝ) :
    -(A*(b*d*h*r)+t*(-c*h*B-b*h*e*r)) = c*B*h*t+b*e*h*t*r-b*d*A*h*r := by ring

theorem solution_printed_product :
    (35:ℝ)/24 ≠ -5/2+5/6+25/8*(5/6) := by norm_num

theorem solution_zero_invasion (a b c g m : ℝ)
    (_hg : 0 < g) (_hm : 0 < m) (_hb : 0 < b) (_hc : 0 < c)
    (ha : a = b*g/m-c) : b*(g/m)-a-c = 0 := by
  rw [ha]
  ring

theorem solution_entropy_factor_error :
    let a : ℝ := 1+1/((1/2)*(1/2))
    let mixed : ℝ := (2-1)*(3/4-1/2)*(3-5/2)
    mixed = 1/8 ∧ a*mixed = 5/8 ∧ a*mixed ≠ mixed := by norm_num

theorem solution_neutral_example :
    (1:ℝ)+1/2*2*(1-2) = 0 ∧ 1-2/3+2/(2+1) = (1:ℝ) ∧
    (1:ℝ)-1/2-1/4*2=0 ∧
    -(3/2:ℝ)*(-4/3)-2=0 ∧ (1:ℝ)/9*(-4/3)-1-(-31/27)=0 ∧
    (-31/27:ℝ)-1/4*(-4/3) = -22/27 ∧ (-22/27:ℝ)<0 := by norm_num

theorem solution_shifted_cubic (x y a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : c < a*b)
    (hr : x^3-3*x*y^2+a*(x^2-y^2)+b*x+c=0)
    (hi : y*(3*x^2-y^2+2*a*x+b)=0) : x < 0 := by
  by_contra! hx
  rcases mul_eq_zero.mp hi with hz|hz
  · subst y
    norm_num at hr
    linarith [pow_nonneg hx 3, mul_nonneg ha.le (sq_nonneg x), mul_nonneg hb.le hx]
  · rw [show y^2=3*x^2+2*a*x+b by linarith] at hr
    linarith [pow_nonneg hx 3, mul_nonneg ha.le (sq_nonneg x),
      mul_nonneg (sq_nonneg a) hx, mul_nonneg hb.le hx]

end BioProblems.Proofs.TumourHunterBasin
