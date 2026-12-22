import BioProblems.Statements.TafamidisTurnoverBalance
open BioProblems.Statements.TafamidisTurnoverBalance

namespace BioProblems.Proofs.TafamidisTurnoverBalance

/- PMC13029652 · QSP model (1)–(11), Appendix A (A1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC13029652/ -/
theorem solution_scale :
    (100:ℝ)/133 ≠ 133/100 ∧ (1:ℝ)/(100/133)=133/100 := by norm_num

theorem solution_balance (a b c d e h g x y z r n m t : ℝ) :
    (r+t*m^4-(h+g)*x-a*x+b*y) + (a*x-(b+e+c)*y+d*z) + (c*y-(d+e)*z) +
      (4*h*x-4*t*m^4-n*m)/4=r-g*x-e*(y+z)-n*m/4 := by ring

theorem solution_binding {a b c d e x y z : ℝ}
    (hy : a*x-(b+e+c)*y+d*z=0) (hz : c*y-(d+e)*z=0) :
    (y+z)*((b+e)*(d+e)+e*c)=a*x*(c+d+e) := by
  linear_combination -(c+d+e)*hy - (b+c+d+e)*hz

theorem solution_ratio {g e u x r : ℝ} (hg : 0 < g) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hr : 0 < r) (h : r=(g+e*u)*x) :
    (x+u*x)/(r/g)=turnover g e u := by
  unfold turnover
  have hx : 0 < x := (mul_pos_iff_of_pos_left (by positivity : 0 < g+e*u)).mp (h ▸ hr)
  rw [h]
  field_simp

theorem solution_elevation {g e u : ℝ} (hg : 0 < g) (he : 0 ≤ e) (hu : 0 < u) :
    1 < turnover g e u ↔ e < g := by
  unfold turnover
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem solution_33 {g e u : ℝ} (hg : 0 < g) (he : 0 ≤ e) (hu : 0 < u) :
    turnover g e u=133/100 ↔ e/g=(100*u-33)/(133*u) := by
  unfold turnover
  rw [div_eq_div_iff (by positivity) (by norm_num : (100:ℝ) ≠ 0),
    div_eq_div_iff hg.ne' (by positivity)]
  constructor <;> intro h <;> linarith

theorem solution_multiple (r g s : ℝ) (hs : 0 < s) :
    (s*r)/(s*g)=r/g := by field_simp

theorem solution_albumin (a b u v z : ℝ) :
    (a*u-b*z)+(-a*v+b*z)=0 ↔ a=0 ∨ u=v := by
  rw [show a*u-b*z+(-a*v+b*z)=a*(u-v) by ring,mul_eq_zero,sub_eq_zero]

theorem solution_threshold {g e u : ℝ} (hg : 0 < g) (he : 0 ≤ e) (hu : 0 < u)
    (h : turnover g e u=133/100) : 33/100 ≤ u := by
  have ht := (solution_33 hg he hu).mp h
  have hx : 0 ≤ (100*u-33)/(133*u) := ht ▸ div_nonneg he hg.le
  rw [le_div_iff₀ (by positivity : 0 < (133:ℝ)*u)] at hx
  linarith

theorem solution_loss_test {g e n m m₀ x x₀ w r : ℝ} (hg : 0 < g)
    (h₀ : r=g*x₀+n*m₀/4) (h₁ : r=g*x+e*w+n*m/4) :
    x₀ < x+w ↔ 0 < (g-e)*w+n*(m₀-m)/4 := by
  rw [← mul_lt_mul_iff_right₀ hg]
  constructor <;> intro h <;> linarith

theorem solution_albumin_counter :
    (3:ℝ)-1+(-3*2+1) ≠ 0 ∧ (3:ℝ)-1+(-3+1)=0 := by norm_num

theorem solution_monomer_counter (h g x y z : ℝ) (hp : 0 < h) (hs : 0 < y+z) :
    h*(x+y+z)-h*x-g > -g := by nlinarith

theorem solution_ambiguity {g e x y z r δ : ℝ} (h : r=g*x+e*(y+z)) :
    r+δ*(y+z)=g*x+(e+δ)*(y+z) := by linarith

theorem solution_stationary_unique {r g e u n x₁ x₂ m₁ m₂ : ℝ}
    (hg : 0 < g) (he : 0 ≤ e) (hu : 0 ≤ u) (hn : 0 ≤ n)
    (a : r=(g+e*u)*x₁+n*m₁/4) (b : r=(g+e*u)*x₂+n*m₂/4)
    (c : x₁ < x₂ → m₁ ≤ m₂) (d : x₂ < x₁ → m₂ ≤ m₁) : x₁=x₂ := by
  have hh : 0 < g+e*u := by positivity
  rcases lt_trichotomy x₁ x₂ with h|h|h
  · linarith [mul_lt_mul_of_pos_left h hh,mul_le_mul_of_nonneg_left (c h) hn]
  · exact h
  · linarith [mul_lt_mul_of_pos_left h hh,mul_le_mul_of_nonneg_left (d h) hn]

end BioProblems.Proofs.TafamidisTurnoverBalance
