import BioProblems.Statements.MdmDelaySpectrum
open BioProblems.Statements.MdmDelaySpectrum

namespace BioProblems.Proofs.MdmDelaySpectrum

/- PMC7072921, Table 1, §3.2 and Figs. 5–6, delay characteristic equation · https://pmc.ncbi.nlm.nih.gov/articles/PMC7072921/ -/
theorem solution_mass (p m x y h f z : ℝ) :
    (1/5+m-x/50+y/5-h*z-p)+(p-y/5-f*z-m) = 1/5-x/50-(h+f)*z := by ring

theorem solution_boundary (s : ℝ) (h : -(13/100)*s-(62/1000)*s = 0) : s=0 := by
  linarith

theorem solution_determinant (u a b c d e f g h v : ℂ) :
    (u+a)*((u+e)*(u+d)+f*g*v)-b*c*(u+d)+h*c*g*v =
    (u+d)*(u^2+(a+e)*u+(a*e-b*c))+g*(f*u+a*f+c*h)*v := by ring

theorem solution_frequency (r q d w t x : ℝ) :
    delayPoly r q d w t x = x^3+(d^2+q^2-2*r)*x^2+
    (r^2+d^2*(q^2-2*r)-t^2)*x+d^2*r^2-w^2 := by unfold delayPoly; ring

theorem solution_simple_root (A B C x y : ℝ) (ha : 0 ≤ A) (hb : 0 < B)
    (hx : 0 ≤ x) (hy : x < y) :
    x^3+A*x^2+B*x+C < y^3+A*y^2+B*y+C := by
  have ht := pow_le_pow_left₀ hx hy.le 3
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy.le 2) ha
  linarith [mul_lt_mul_of_pos_left hy hb]

theorem solution_cubic_direction (x a b : ℝ) (hx : 0 < x) (ha : 0 < a) (hb : b < 0) :
    0 < -a*x/b := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hx) hb

end BioProblems.Proofs.MdmDelaySpectrum
