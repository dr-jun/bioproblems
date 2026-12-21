import BioProblems.Statements.ElasticPhaseUniqueness
open BioProblems.Statements.ElasticPhaseUniqueness

namespace BioProblems.Proofs.ElasticPhaseUniqueness

/- Lima, defn:U, defn:S, w:1–4 and Continuous dependence (cts), A1–A5, B1–B2, C1–C3
   https://arxiv.org/src/1912.01945 -/

/-- Closure of the dual energy estimate. d is the H¹ phase norm squared,
    z the nutrient norm squared, w the full elastic energy difference.
    The positive mixing parameter is absorbed in the normalization. -/
theorem solution_absorption (x y d z w r e p q k h : ℝ)
    (hp : p + 4*e*d + w ≤ k*x + h*r + z)
    (hq : q + 2*z ≤ k*y + h*r)
    (hi : 2*h*r ≤ e*d + (h^2/e)*x) :
    p+q+3*e*d+w+z ≤ (k+h^2/e)*x + k*y := by
  linarith

/-- Zero initial difference propagates even if the nutrient time scale vanishes. -/
theorem solution_zero (x y β D M : ℝ → ℝ)
    (hb : ∀ t, 0 ≤ β t) (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t)
    (hd : ∀ t, 0 ≤ D t)
    (h : ∀ t, 0 ≤ t → dualEnergy (x t) (β t) (y t) + D t ≤
      M t * dualEnergy (x 0) (β 0) (y 0))
    (h0 : x 0 = 0) (h1 : β 0 * y 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    x t = 0 ∧ β t * y t = 0 ∧ D t = 0 := by
  have hu := h t ht
  simp only [dualEnergy, h0, h1, add_zero, mul_zero] at hu
  have hn := mul_nonneg (hb t) (hy t)
  refine ⟨?_,?_,?_⟩ <;> linarith [hd t, hx t]

theorem solution_interpolation (r x d e : ℝ) (hd : 0 < d) (h : r^2 ≤ x*d) :
    2*e*r ≤ d*e^2 + x := by
  by_contra! hn
  nlinarith [sq_nonneg (e*d-r), mul_lt_mul_of_pos_right hn hd]

/-- B=kappa=h=0, T=1, nutrient difference identically one. -/
theorem solution_no_uniform_constant (K : ℝ) (hk : 0 < K) :
    ∃ β : ℝ, 0 < β ∧ K*β < β+1 := by
  exact ⟨1/K, by positivity, by rw [mul_one_div_cancel hk.ne']; linarith [one_div_pos.mpr hk]⟩

theorem solution_corrected_control (β z : ℝ) (hb : 0 < β) :
    (1+1/β)*(β*z) = β*z+z := by
  field_simp

end BioProblems.Proofs.ElasticPhaseUniqueness
