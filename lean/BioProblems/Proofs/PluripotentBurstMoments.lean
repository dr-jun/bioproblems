import BioProblems.Statements.PluripotentBurstMoments

open BioProblems.Statements.PluripotentBurstMoments

namespace BioProblems.Proofs.PluripotentBurstMoments

noncomputable section

theorem solution_generator (g k n x : ℝ) :
    2*g*((x+n)^2-x^2) + k*x*((x-1)^2-x^2) = second g k n (n^2) x (x^2) := by
  unfold second
  ring

theorem solution_mean (g k m q x y : ℝ) (hk : 0 < k) (h : BurstBalanced g k m q x y) :
    x = 2*g*m/k := by
  have hz := h.1
  unfold drift at hz
  rw [eq_div_iff hk.ne']
  linarith

theorem solution_variance (g k m q x y : ℝ) (hk : 0 < k) (h : BurstBalanced g k m q x y) :
    y-x^2 = g*(q+m)/k := by
  rcases h with ⟨h1,h2⟩
  unfold drift at h1
  unfold second at h2
  rw [eq_div_iff hk.ne']
  linear_combination (x-1/2)*h1 - (1/2)*h2

theorem solution_poisson_fano (g k m x y : ℝ) (hk : 0 < k) (hx : 0 < x)
    (h : BurstBalanced g k m (m^2+m) x y) : (y-x^2)/x = 1 + m/2 := by
  rw [solution_variance _ _ _ _ _ _ hk h, div_eq_iff hx.ne', solution_mean _ _ _ _ _ _ hk h]
  ring

theorem solution_identify (g k m x y : ℝ) (hk : 0 < k) (hx : 0 < x)
    (h : BurstBalanced g k m (m^2+m) x y) :
    m = 2*((y-x^2)/x-1) ∧ g/k = x/(2*m) := by
  have hp := solution_poisson_fano g k m x y hk hx h
  have he := solution_mean _ _ _ _ _ _ hk h
  have hm : m ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_div] at he
    exact hx.ne' he
  rw [he] at ⊢
  constructor
  · rw [← he]
    linarith
  · field_simp

theorem solution_clock_scale (g k m q x y c : ℝ) (h : BurstBalanced g k m q x y) :
    BurstBalanced (c*g) (c*k) m q x y := by
  rcases h with ⟨h1,h2⟩
  unfold BurstBalanced drift second
  unfold drift at h1
  unfold second at h2
  constructor
  · linear_combination c*h1
  · linear_combination c*h2

end

end BioProblems.Proofs.PluripotentBurstMoments
