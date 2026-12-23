import BioProblems.Statements.UnilateralBlockDirection
open BioProblems.Statements.UnilateralBlockDirection

namespace BioProblems.Proofs.UnilateralBlockDirection

/- PMC12328334 · Dixon response rule and Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12328334/ -/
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

theorem solution_opposite_reported_5 (x : ℝ) (hx : (2573633/250000) < x ∧ x < (2058907/200000)) :
    ¬ ((2059/200) ≤ x ∧ x ≤ (2061/200)) := by
  intro h
  linarith

theorem solution_complement (p : ℝ) :
    95/100 ≤ 1-p ↔ p ≤ 5/100 := by constructor <;> intro h <;> linarith

theorem solution_sign (a b x y z : ℝ) (hb : 0 < b) (hz : 0 < z)
    (h : level a b x 0) (h' : level a b y (-z)) :
    y < x ∧ ¬ level a b y z := by
  refine ⟨(solution_quantile_order a b y x (-z) 0 hb h' h).mpr (by linarith),?_⟩
  unfold level at *
  intro t
  linarith

theorem solution_relabel (a b x z : ℝ) :
    level a b x (-z) ↔ level (-a) (-b) x z := by
  unfold level
  constructor <;> intro h <;> linarith

theorem solution_boundary_round (x : ℝ)
    (h : 10294532/1000000 < x ∧ x < 10294535/1000000) :
    10285/1000 < x ∧ x < 10295/1000 := by constructor <;> linarith

end BioProblems.Proofs.UnilateralBlockDirection
