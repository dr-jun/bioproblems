import BioProblems.Statements.EpiduralProbitCorrection
open BioProblems.Statements.EpiduralProbitCorrection

namespace BioProblems.Proofs.EpiduralProbitCorrection

/- PMC11559227 · Results, Figs. 2–3, Discussion and Conclusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC11559227/ -/
theorem solution_inverse (a b x z : ℝ) (hb : 0 < b) :
    level a b x z ↔ x=(z-a)/b := by
  unfold level
  rw [eq_div_iff hb.ne']
  constructor <;> intro h <;> nlinarith

theorem solution_quantile_order (a b x y u v : ℝ) (hb : 0 < b)
    (hx : level a b x u) (hy : level a b y v) :
    (x < y ↔ u < v) := by
  unfold level at *
  rw [← hx, ← hy, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hb]

theorem solution_global_unique (f : ℝ × ℝ → ℝ)
    (h : ∀ x y, x ≠ y → f x + f y < 2*f (((x.1+y.1)/2),((x.2+y.2)/2)))
    (x y : ℝ × ℝ) (hx : ∀ z, f z ≤ f x) (hy : ∀ z, f z ≤ f y) : x = y := by
  by_contra ne
  have hh := h x y ne
  linarith [hx ((x.1+y.1)/2,(x.2+y.2)/2),hy ((x.1+y.1)/2,(x.2+y.2)/2)]

theorem solution_negative_curvature (u v p q r t : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hrt : r ≠ t) (h : u ≠ 0 ∨ v ≠ 0) :
    0 < p*(u+r*v)^2 + q*(u+t*v)^2 := by
  by_cases h1 : u+r*v = 0
  · have h2 : u+t*v ≠ 0 := by
      intro hz
      have hv : v = 0 := (mul_eq_zero.mp (show (r-t)*v = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr hrt)
      rw [hv,mul_zero,add_zero] at h1
      exact h.elim (fun a => a h1) (fun a => a hv)
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hq (sq_pos_of_ne_zero h2))
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (sq_pos_of_ne_zero h1)) (by positivity)

theorem solution_epidural_reported_90 (x : ℝ) (hx : (1015373/1000000) < x ∧ x < (63461/62500)) :
    ¬ ((2209/2000) ≤ x ∧ x ≤ (2211/2000)) := by
  intro h
  linarith

theorem solution_invalid_p :
    ¬ ((0:ℝ) ≤ 1629/1000 ∧ (1629:ℝ)/1000 ≤ 1) := by norm_num

theorem solution_goodness (p : ℝ) (hp : p ≤ 1) : p ≠ 1629/1000 := by linarith

theorem solution_printed_counter (a b z : ℝ)
    (ha : -23665/10000 ≤ a) (hb : 35915/10000 ≤ b)
    (hz : z ≤ 128155157/100000000) :
    ¬ level a b (1105/1000) z := by
  unfold level
  intro h
  linarith

theorem solution_corrected (x z : ℝ)
    (hz : 128155156/100000000 < z ∧ z < 128155157/100000000)
    (h : level (-2366/1000) (3592/1000) x z) :
    10145/10000 < x ∧ x < 10155/10000 := by
  unfold level at h
  constructor <;> linarith

theorem solution_published_median (x : ℝ) :
    level (-2366/1000) (3592/1000) x 0 ↔ x=1183/1796 := by
  unfold level
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.EpiduralProbitCorrection
