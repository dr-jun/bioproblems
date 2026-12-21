import BioProblems.Statements.AutophagyScheduleBounds
open BioProblems.Statements.AutophagyScheduleBounds

namespace BioProblems.Proofs.AutophagyScheduleBounds

/- PMC6363771 · Eqs. 1a–f, 2–6, Figs. 3–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6363771/ -/
theorem solution_balance (t δ w area input : ℝ) (h : t*w = input-δ*area) :
    input = cost t δ w area := by unfold cost; linarith

theorem solution_effort {t δ w area input : ℝ} (h : t*w = input-δ*area)
    (hd : 0 < δ) (ha : 0 < area) : t*w < input := by
  linarith [mul_pos hd ha]

theorem solution_upper {t k gain avg span ε lo y₀ y₁ : ℝ}
    (ht : 0 < t) (hk : 0 < k) (hg : 0 ≤ gain)
    (havg : avg ≤ span) (hy : lo*span ≤ y₀)
    (he : -(2*ε) ≤ y₁)
    (h : t*y₁ = gain*avg-k*y₀) : (k*lo-gain)*span ≤ 2*t*ε := by
  nlinarith [mul_le_mul_of_nonneg_left havg hg, mul_le_mul_of_nonneg_left hy hk.le,
    mul_le_mul_of_nonneg_left he ht.le]

theorem solution_lower {t k gain a span ε hi y z : ℝ}
    (ht : 0 < t) (hk : 0 < k) (hg : 0 ≤ gain)
    (ha : 0 ≤ a) (hy : y ≤ hi*span) (he : z ≤ 2*ε)
    (h : t*z = gain*a-k*y) : -k*hi*span ≤ 2*t*ε := by
  nlinarith [mul_le_mul_of_nonneg_left hy hk.le, mul_le_mul_of_nonneg_left he ht.le,
    mul_nonneg hg ha]

theorem solution_steady {w δ : ℝ} (hw : 0 < w) (hd : 0 < δ) :
    δ*w - δ*w = 0 ∧ 0 < δ*w := ⟨sub_self _,mul_pos hd hw⟩

theorem solution_quadrature (dt u₀ u₁ a b : ℝ) :
    dt*(a*(u₀+u₁)+b*(u₀+u₁)) = dt*(a*u₀+b*u₀)+dt*(a*u₁+b*u₁) := by ring

theorem solution_inverse {t k₂ k₃ k₄ x y g dy ddy dx : ℝ}
    (h : t*dy = k₃*x-k₄*y) (h' : t*ddy = k₃*dx-k₄*dy)
    (h₄ : t*dx = (1-x)*g-k₂*x) (hk : 0 < k₃) (hx : x < 1) :
    g = (t^2*ddy+t*(k₂+k₄)*dy+k₂*k₄*y)/(k₃-t*dy-k₄*y) := by
  have hp : 0 < k₃-t*dy-k₄*y := by nlinarith [mul_pos hk (sub_pos.mpr hx)]
  rw [eq_div_iff hp.ne']
  linear_combination -(g+k₂)*h - t*h' - k₃*h₄

theorem solution_inputs {x a b m : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : b ≤ m)
    (h : 0 ≤ m) (hm : a ≤ m) : x*a*b ≤ x*m^2 := by
  rw [mul_assoc,sq]
  apply mul_le_mul_of_nonneg_left _ hx
  exact (mul_le_mul_of_nonneg_left hb ha).trans (mul_le_mul_of_nonneg_right hm h)

theorem solution_scalar_cost (dt u₀ u₁ : ℝ) (hd : 0 < dt) (h : 0 < u₀+u₁) :
    dt*(u₀+u₁)/2 > dt*((u₀-u₀)+(u₁-u₁))/2 := by
  simpa using half_pos (mul_pos hd h)

theorem solution_derivative_index :
    (∑ i ∈ Finset.range 2, (if i = 0 then (-1:ℝ)/2 else 1/2) * (i:ℝ)) = 1/2 ∧
    (∑ i ∈ Finset.range 2, (if i = 0 then (-1:ℝ)/2 else 1/2) * (1:ℝ)) = 0 := by
  norm_num [Finset.sum_range_succ]

end BioProblems.Proofs.AutophagyScheduleBounds
