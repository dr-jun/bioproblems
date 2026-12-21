import BioProblems.Statements.AirwayNoiseBalance
open BioProblems.Statements.AirwayNoiseBalance

namespace BioProblems.Proofs.AirwayNoiseBalance

/- PMC4948767, Table 1, Fig. 2, (2)–(19)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4948767.1/PMC4948767.1.xml -/

theorem solution_covariance (a b c d u v w x y z : ℝ)
    (hx : 2*a*x - 2*b*y = u) (hy : (a+d)*y-(a-c)*x-b*z = v)
    (hz : 2*d*z-2*(a-c)*y=w) :
    2*(a+d)*(a*d-b*(a-c))*x = diagX a b c d u v w ∧
    2*(a+d)*(a*d-b*(a-c))*z = diagY a b c d u v w := by
  rw [← hx, ← hy, ← hz]
  unfold diagX diagY
  constructor <;> ring

theorem solution_strict_minimum (a b c d p q r : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : 2*b ≤ d)
    (hh : 0 < a*d-b*(a-c)) (hq : 0 ≤ q) (hp : q ≤ p) (hn : 0 < p) :
    diagX a b c d 0 0 (2*r) < diagX a b c d (2*p) (q-3*p) (2*r+4*p-2*q) ∧
    diagY a b c d 0 0 (2*r) < diagY a b c d (2*p) (q-3*p) (2*r+4*p-2*q) := by
  unfold diagX diagY
  have h₁ := mul_nonneg (sub_nonneg.mpr hp)
    (mul_nonneg (show 0 ≤ d-b by linarith) (show 0 ≤ d-2*b by linarith))
  have h₂ := mul_nonneg hq (sq_nonneg (d-b))
  have h₃ := mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg ha hc)
  constructor
  · linarith only [h₁,h₂,mul_pos hn hh]
  · linarith only [h₃,mul_nonneg hn.le (sq_nonneg c),mul_pos
      (show 0 < 2*p-q by linarith) hh]

theorem solution_airway_errata :
    (1 : ℝ) - 1 + 2 ≠ 0 ∧ ((1 : ℝ) + 1 + 2) / 2 ≠ (1+2) ∧
    ¬ ((0 : ℝ) = 1-1+2) := by norm_num

theorem solution_airway_noise (q4 q5 q7 q9 h v : ℝ)
    (he : q9 = q4-q5+q7) (hv : 2*h*v = q4+q5+q7+q9) (hh : h ≠ 0) :
    v = (q4+q7)/h := by
  apply (eq_div_iff hh).mpr
  linear_combination (hv + he) / 2

theorem solution_zero_intensity (f : ℝ → ℝ) (x b : ℝ)
    (hn : ∀ y, 0 ≤ f y) (hz : f x = 0) (hd : HasDerivAt f b x) :
    b = 0 := by
  have hm : IsLocalMin f x := (show IsMinOn f Set.univ x from
    fun y _ => by rw [hz]; exact hn y).isLocalMin Filter.univ_mem
  exact hm.hasDerivAt_eq_zero hd

theorem solution_cilia (h k l a b c v r z : ℝ)
    (hr : (h+k)*r = l*v-2*a) (hz : k*z = c+a+l*r)
    (hv : h*v = a+b) :
    h*k*(h+k)*z = h*(h+k)*(c+a)+l^2*(a+b)-2*h*l*a := by
  linear_combination h*l*hr + h*(h+k)*hz + l^2*hv

end BioProblems.Proofs.AirwayNoiseBalance
