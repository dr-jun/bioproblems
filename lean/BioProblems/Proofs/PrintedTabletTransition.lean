import BioProblems.Statements.PrintedTabletTransition
open BioProblems.Statements.PrintedTabletTransition

namespace BioProblems.Proofs.PrintedTabletTransition

/- PMC12349063 · §3.4, Eq. (1), Table 6, Fig. 11, response surfaces · https://pmc.ncbi.nlm.nih.gov/articles/PMC12349063/ -/
theorem solution_window {a b m x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hx : 0 ≤ x) (hxy : x < y) :
    b/a*x^m < b/a*y^m :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hm) (div_pos hb ha)

theorem solution_crossover {a b m t : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (ht : 0 < t) :
    b/a*t^m > 1 ↔ t > (a/b)^(m⁻¹) := by
  have he : ((a/b)^(m⁻¹))^m = a/b := by
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hm.ne', Real.rpow_one]
  have hl := Real.rpow_lt_rpow_iff (show 0 ≤ (a/b)^(m⁻¹) by positivity) ht.le hm
  rw [he] at hl
  change 1 < b/a*t^m ↔ (a/b)^(m⁻¹) < t
  rw [← hl, div_lt_iff₀ hb]
  field_simp

theorem solution_R2_early : (662/452:ℝ)* (5:ℝ)^((388:ℝ)/1000) > 1 := by
  have h := Real.one_le_rpow (show (1:ℝ) ≤ 5 by norm_num)
    (show (0:ℝ) ≤ 388/1000 by norm_num)
  linarith

theorem solution_R13_late : (105/1220:ℝ)*(125:ℝ)^((447:ℝ)/1000) < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<125 by norm_num)
    (show (447:ℝ)/1000 < 1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have b : Real.sqrt 125 < 23/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 125 by norm_num)]
  linarith

theorem solution_inverse_response {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    1/v^2 < 1/u^2 := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

end BioProblems.Proofs.PrintedTabletTransition
