import BioProblems.Statements.PneumoperitoneumPairs
open BioProblems.Statements.PneumoperitoneumPairs

namespace BioProblems.Proofs.PneumoperitoneumPairs

/- PMC6998344 · Dixon up-and-down rule, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6998344/ -/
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

theorem solution_men_crossover :
    ((19+23+21+17+19+21 : ℝ) / 4) / 6 = (5) ∧
    (((19/4-(5))^2+(23/4-(5))^2+(21/4-(5))^2+(17/4-(5))^2+(19/4-(5))^2+(21/4-(5))^2 : ℝ) / 5) = (11/40) := by norm_num

theorem solution_women_crossover :
    ((17+15+19+17+15+17 : ℝ) / 4) / 6 = (25/6) ∧
    (((17/4-(25/6))^2+(15/4-(25/6))^2+(19/4-(25/6))^2+(17/4-(25/6))^2+(15/4-(25/6))^2+(17/4-(25/6))^2 : ℝ) / 5) = (17/120) := by norm_num

theorem solution_men_women_50 (x y : ℝ)
    (hx : (5160423/1000000) < x ∧ x < (2580213/500000)) (hy : (4300783/1000000) < y ∧ y < (2150393/500000)) :
    (859637/1000000) < x-y ∧ x-y < (859643/1000000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_men_women_95 (x y : ℝ)
    (hx : (1593181/250000) < x ∧ x < (6372727/1000000)) (hy : (329247/62500) < y ∧ y < (1053591/200000)) :
    (1104769/1000000) < x-y ∧ x-y < (44191/40000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_men_reported_95 (x : ℝ) (hx : (1593181/250000) < x ∧ x < (6372727/1000000)) :
    ¬ ((1237/200) ≤ x ∧ x ≤ (1239/200)) := by
  intro h
  linarith

theorem solution_difference : (5:ℝ)-25/6=5/6 ∧ (25:ℝ)/6 < 5 := by norm_num

theorem solution_male_corrected (x : ℝ) (h : 6372724/1000000 < x ∧ x < 6372727/1000000) :
    6365/1000 < x ∧ x < 6375/1000 := by constructor <;> linarith

theorem solution_boundary_response (x : ℝ) :
    (¬ x < 20 ∧ ¬ 20 < x) ↔ x=20 := by constructor <;> intro h <;> grind

end BioProblems.Proofs.PneumoperitoneumPairs
