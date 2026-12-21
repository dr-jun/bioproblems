import BioProblems.Statements.DegenerateFluxShooting
open BioProblems.Statements.DegenerateFluxShooting

namespace BioProblems.Proofs.DegenerateFluxShooting

/- df:front, frontdef1–2, main1–2, BC1bis, BC2, Ode2, linSd, asym3
   https://arxiv.org/src/2103.07775 -/

/-- x = 1-v. Difference of p² in this coordinate; p = -dv/dy. -/
theorem solution_comparison (a b v p q r c s t : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hv : 0 < v) (hv1 : v < 1) (hu : b < a) (hp : q ≤ p)
    (hs : s = 2*(force a v r-c*p)) (ht : t = 2*(force b v r-c*q)) :
    s < t := by
  have hh : 0 < r*(a-b)*v*(1-v) := by
    have := sub_pos.mpr hu
    have := sub_pos.mpr hv1
    positivity
  unfold force at hs ht
  nlinarith [mul_le_mul_of_nonneg_left hp hc.le]

theorem solution_logit (a b v p q c d : ℝ) (hc : 0 < c)
    (hu : b < a) (hp : 0 < p) (hq : p ≤ q) (hg : 0 < gap b v d) :
    gap b v d/(c*q) < gap a v d/(c*p) := by
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left hg.le (by positivity)
    (mul_le_mul_of_nonneg_left hq hc.le))
  apply div_lt_div_of_pos_right _ (by positivity)
  unfold gap
  linarith

theorem solution_no_replacement (d u v : ℝ) (hd : 0 < d)
    (hu : u < 1-d) (hv : v ≤ 1) : gap u v d < 0 := by
  unfold gap
  nlinarith

theorem solution_threshold (u v p d : ℝ) (hd : 0 < d) (hp : 0 < p)
    (h : gap u v d = 0) (a : ℝ) :
    a*gap u v d - d*p < 0 := by rw [h]; nlinarith

theorem solution_tail (r d L : ℝ) (hr : 0 < r) (h : r*L = d-L) :
    L = d/(1+r) := by rw [eq_div_iff (by positivity : 1+r ≠ 0)]; linarith

/-- At resonance, the rescaled forcing includes a nonzero linear term. -/
theorem solution_resonance_defect (B : ℝ) (hb : 0 < B) :
    ∃ y : ℝ, y < 0 ∧ (5/8)*(1/2)*(1/4)*y < -B := by
  exact ⟨-16*B, by linarith, by linarith⟩

theorem solution_resonance_repair (r d μ c : ℝ) (hr : 0 < r) (hd : 0 < d)
    (hm : 0 < μ) (hc : 0 < c) (h : resonance d c r μ) :
    ∃ K : ℝ, 0 < K ∧ ((2*μ)^2+c*(2*μ)-d*r)*K = r*d*μ := by
  refine ⟨r*d*μ/(3*μ^2+c*μ), by positivity, ?_⟩
  rw [show (2*μ)^2+c*(2*μ)-d*r = 3*μ^2+c*μ by linarith [h.2]]
  exact mul_div_cancel₀ _ (by positivity)

end BioProblems.Proofs.DegenerateFluxShooting
