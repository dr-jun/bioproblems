import BioProblems.Statements.AdherenceMoments

namespace BioProblems.Proofs.AdherenceMoments
open BioProblems.Statements.AdherenceMoments

theorem solution_boost_moments (a p b : ℝ) :
    let μ := p*(1+b*(1-p))
    let v := p*(1+(2*b+b^2)*(1-p))-μ^2
    let c := -p^2*b*(1-p)*(1+b*(1-p))
    (1-a)*(v+2*a*c)+(1+a)*(1-μ)^2 =
      (1-p)*(1-a*(2*p-1))+p*(1-p)*gap a p b := by
  simp only [gap,coeff,lin]
  ring

theorem solution_optimal_boost (a p b : ℝ) (ha : 0 < a) (hu : a < 1)
    (hp : 0 < p) (hv : p < 1) :
    0 ≤ gap a p b - gap a p (lin a p/coeff a p) ∧
    (gap a p b = gap a p (lin a p/coeff a p) ↔ b = lin a p/coeff a p) := by
  have H : 0 < coeff a p := by
    unfold coeff
    have hq : 0 < 1-p := by linarith
    exact add_pos (by linarith) (by positivity)
  have h : gap a p b - gap a p (lin a p/coeff a p) =
      coeff a p*(b-lin a p/coeff a p)^2 := by
    unfold gap
    field_simp
    ring
  constructor
  · rw [h]; positivity
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right H.ne', sq_eq_zero_iff, sub_eq_zero]

theorem solution_peak_limited (a p b : ℝ) (ha : 0 < a) (hu : a < 1)
    (hp : 0 < p) (hv : p < 1) (hb : b < a) : gap a p a < gap a p b := by
  have hq : 0 < 1-p := by linarith
  have hc : 0 < coeff a p := by unfold coeff; exact add_pos (by linarith) (by positivity)
  have hr : 0 < 1+a-2*a^2*p := by
    nlinarith [mul_pos (sq_pos_of_pos ha) hq, mul_pos ha (sub_pos.mpr hu)]
  have h : 0 < lin a p - a*coeff a p := by
    have ht := mul_pos (mul_pos ha hq) hr
    unfold lin coeff
    linarith
  have : 0 < (a-b)*(2*(lin a p-a*coeff a p)+coeff a p*(a-b)) :=
    mul_pos (sub_pos.mpr hb) (add_pos (by positivity) (mul_pos hc (sub_pos.mpr hb)))
  unfold gap
  linarith

theorem solution_cv_repair (m v : ℝ) (hm : 0 < m) :
    v / m^2 * m^2 = v ∧ ((1/12 : ℝ)/(1/2)^2 = 1/3) ∧ (1/3 : ℝ) ≠ 1/12 := by
  exact ⟨div_mul_cancel₀ _ (by positivity), by norm_num, by norm_num⟩

theorem solution_all_lags (p a : ℝ) (hp : 0 < p) (_hu : p ≤ 1)
    (ha : 0 < a) (hv : a < 1) :
    (1-a)/(1+a)*(2*(1-p)/p-2*a*(1-p)/(1-a*(1-p))) =
    2*(1-p)*(1-a)^2/(p*(1+a)*(1-a*(1-p))) := by
  have : 0 < 1-a*(1-p) := by nlinarith
  field_simp
  ring

theorem solution_all_counterexample :
    let a : ℝ := 1/2
    let p : ℝ := 1/2
    2*(1-p)*(1-a)^2/(p*(1+a)*(1-a*(1-p))) = 4/9 ∧
    2*(1-p)*(1-a)^2/((1+a)*(1-p*a*(1-p))) = 4/21 ∧ (4/9 : ℝ) ≠ 4/21 := by
  norm_num

theorem solution_reset_minimum (d e z : ℝ) (hd : 0 < d) (he : 0 < e) :
    cycle d e z - cycle d e (d/e) = (z-d/e)^2 / d ∧
    (cycle d e (d/e) < cycle d e z ↔ z ≠ d/e) := by
  have h : cycle d e z - cycle d e (d/e) = (z-d/e)^2 / d := by
    unfold cycle
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [← sub_pos, h, div_pos_iff_of_pos_right hd, sq_pos_iff, sub_ne_zero]

theorem solution_capped_reset (d e z L : ℝ) (hd : 0 < d) (he : 0 < e)
    (hl : L ≤ d/e) (hz : z < L) : cycle d e L < cycle d e z := by
  have h : (L-d/e)^2 < (z-d/e)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hz) (show 0 < 2*(d/e)-L-z by linarith)]
  linarith [(solution_reset_minimum d e z hd he).1, (solution_reset_minimum d e L hd he).1,
    div_lt_div_of_pos_right h hd]

theorem solution_reset_gap (a z : ℝ) (m : ℕ) :
    a^m*z + (1-a)*(z*∑ i ∈ Finset.range m, a^i) = z := by
  have h := geom_sum_mul a m
  linear_combination -z * h

end BioProblems.Proofs.AdherenceMoments
