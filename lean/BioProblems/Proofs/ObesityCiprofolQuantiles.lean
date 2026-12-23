import BioProblems.Statements.ObesityCiprofolQuantiles
open BioProblems.Statements.ObesityCiprofolQuantiles

namespace BioProblems.Proofs.ObesityCiprofolQuantiles

/- PMC12051986 · Modified Dixon design, Figs. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12051986/ -/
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

theorem solution_nonObese_obese_50 (x y : ℝ)
    (hx : (43361/125000) < x ∧ x < (346891/1000000)) (hy : (2227/8000) < y ∧ y < (139189/500000)) :
    (6851/100000) < x-y ∧ x-y < (17129/250000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_nonObese_obese_95 (x y : ℝ)
    (hx : (384051/1000000) < x ∧ x < (192027/500000)) (hy : (20853/62500) < y ∧ y < (333651/1000000)) :
    (63/1250) < x-y ∧ x-y < (25203/500000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_relative (x y : ℝ)
    (hx : 346888/1000000 < x ∧ x < 346891/1000000)
    (hy : 278375/1000000 < y ∧ y < 278378/1000000) :
    80/100 < y/x ∧ y/x < 81/100 := by
  have hp : 0 < x := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

end BioProblems.Proofs.ObesityCiprofolQuantiles
