import BioProblems.Statements.AnxietyPainProbit
open BioProblems.Statements.AnxietyPainProbit

namespace BioProblems.Proofs.AnxietyPainProbit

/- PMC11635161 · Methods, Table 2 and Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11635161/ -/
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

theorem solution_reliefA_reliefN_50 (x y : ℝ)
    (hx : (3313/25000) < x ∧ x < (132523/1000000)) (hy : (22977/200000) < y ∧ y < (14361/125000)) :
    (551/31250) < x-y ∧ x-y < (8819/500000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_reliefA_reliefN_95 (x y : ℝ)
    (hx : (203597/1000000) < x ∧ x < (509/2500)) (hy : (291/1600) < y ∧ y < (90939/500000)) :
    (21719/1000000) < x-y ∧ x-y < (869/40000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_noPainA_noPainN_50 (x y : ℝ)
    (hx : (82983/500000) < x ∧ x < (165969/1000000)) (hy : (14223/100000) < y ∧ y < (142233/1000000)) :
    (23733/1000000) < x-y ∧ x-y < (23739/1000000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_noPainA_noPainN_95 (x y : ℝ)
    (hx : (249003/1000000) < x ∧ x < (124503/500000)) (hy : (27709/125000) < y ∧ y < (8867/40000)) :
    (427/15625) < x-y ∧ x-y < (13667/500000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_noPainA_reliefA_50 (x y : ℝ)
    (hx : (82983/500000) < x ∧ x < (165969/1000000)) (hy : (3313/25000) < y ∧ y < (132523/1000000)) :
    (33443/1000000) < x-y ∧ x-y < (33449/1000000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_noPainA_reliefA_95 (x y : ℝ)
    (hx : (249003/1000000) < x ∧ x < (124503/500000)) (hy : (203597/1000000) < y ∧ y < (509/2500)) :
    (45403/1000000) < x-y ∧ x-y < (45409/1000000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_noPainN_reliefN_50 (x y : ℝ)
    (hx : (14223/100000) < x ∧ x < (142233/1000000)) (hy : (22977/200000) < y ∧ y < (14361/125000)) :
    (13671/500000) < x-y ∧ x-y < (6837/250000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_noPainN_reliefN_95 (x y : ℝ)
    (hx : (27709/125000) < x ∧ x < (8867/40000)) (hy : (291/1600) < y ∧ y < (90939/500000)) :
    (19897/500000) < x-y ∧ x-y < (199/5000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_reliefN_reported_50 (x : ℝ) (hx : (22977/200000) < x ∧ x < (14361/125000)) :
    ¬ ((227/2000) ≤ x ∧ x ≤ (229/2000)) := by
  intro h
  linarith

theorem solution_reliefN_reported_95 (x : ℝ) (hx : (291/1600) < x ∧ x < (90939/500000)) :
    ¬ ((367/2000) ≤ x ∧ x ≤ (369/2000)) := by
  intro h
  linarith

theorem solution_reliefA_reported_95 (x : ℝ) (hx : (203597/1000000) < x ∧ x < (509/2500)) :
    ¬ ((403/2000) ≤ x ∧ x ≤ (81/400)) := by
  intro h
  linarith

theorem solution_ratio_counter :
    (133:ℝ)/1000/(114/1000) ≠ 18/1000 ∧
    (133:ℝ)/1000/(114/1000) = 7/6 ∧
    (133:ℝ)/1000-114/1000 = 19/1000 := by norm_num

theorem solution_ratio_robust (a b : ℝ)
    (ha : 1325/10000 ≤ a) (hb : 0 < b ∧ b ≤ 1145/10000) :
    1 < a/b := by rw [lt_div_iff₀ hb.1]; linarith

theorem solution_doses :
    (12:ℝ)/10 = 6/5 ∧ (14:ℝ)/12 ≠ 6/5 ∧
    (17:ℝ)/14 ≠ 6/5 ∧ (20:ℝ)/17 ≠ 6/5 ∧
    (10:ℝ)*(6/5)^4 = 20736/1000 := by norm_num

theorem solution_conditional_wald (p : ℝ) (hp : 104/1000 < p) :
    ¬ p < 5/100 := by linarith
theorem solution_corrected_gap (x y : ℝ)
    (hx : 132520/1000000 < x ∧ x < 132523/1000000)
    (hy : 114885/1000000 < y ∧ y < 114888/1000000) :
    175/10000 < x-y ∧ x-y < 185/10000 ∧ 115/100 < x/y ∧ x/y < 116/100 := by
  have hp : 0 < y := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.AnxietyPainProbit
