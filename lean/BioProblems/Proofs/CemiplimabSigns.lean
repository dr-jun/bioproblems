import BioProblems.Statements.CemiplimabSigns
open BioProblems.Statements.CemiplimabSigns

namespace BioProblems.Proofs.CemiplimabSigns

/- PMC10409993 · Markov model, Weibull parameters, Tables 1, 3 and 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10409993/ -/
theorem solution_positive (w c e : ℝ) (h : 0 < e) :
    0 ≤ gain w c e ↔ c/e ≤ w := by
  rw [div_le_iff₀ h]
  exact sub_nonneg

theorem solution_negative (w c e : ℝ) (h : e < 0) :
    0 ≤ gain w c e ↔ w ≤ c/e := by
  rw [le_div_iff_of_neg h]
  exact sub_nonneg

theorem solution_zero (w c : ℝ) : 0 ≤ gain w c 0 ↔ c ≤ 0 := by
  simp [gain]

/-- Sharp lower and upper margins for closed rounding boxes. -/
theorem solution_box (w c e r s : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∀ d q : ℝ, c-r ≤ d → d ≤ c+r → e-s ≤ q → q ≤ e+s → 0 < gain w d q)
    ↔ 0 < gain w (c+r) (e-s) := by
  constructor
  · intro h
    exact h (c+r) (e-s) (by linarith) le_rfl le_rfl (by linarith)
  · intro h d q _ hd hq _
    unfold gain at *
    linarith [mul_le_mul_of_nonneg_left hq hw]

theorem solution_overall_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_overall0 w ↔ (0) ≤ w ∧ w ≤ (7966700/31) := by
  unfold best_overall0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_overall_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_overall1 w ↔ (7966700/31) ≤ w := by
  unfold best_overall1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_year0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x0 w ↔ (0) ≤ w ∧ w ≤ (3983350/33) := by
  unfold best_year0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x1 w ↔ (3983350/33) ≤ w := by
  unfold best_year0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_price_limit (a : ℝ) :
    (0 ≤ gain 38201 (79667-a) (31/100) ↔ 6782469/100 ≤ a) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price_rounding :
    (184085:ℝ)/1000 < 152138/100*(121/1000) ∧
    (152138:ℝ)/100*(121/1000) < 184095/1000 := by norm_num

theorem solution_female_counter :
    ¬ ((38201:ℝ) < -376641) ∧ gain 38201 376641 (-1) < 0 ∧
      0 < gain 38201 (-376641) 1 := by norm_num [gain]

theorem solution_revised_subgroup (q r : ℝ) :
    (0 < gain 38201 (r*q) q ↔ (r < 38201 ∧ 0 < q) ∨ (38201 < r ∧ q < 0)) := by
  rw [show gain 38201 (r*q) q=(38201-r)*q by unfold gain; ring,mul_pos_iff]
  simp only [sub_pos,sub_neg]

theorem solution_no_reverse (q r : ℝ) (hc : 0 < r*q) (hr : r < 0 ∨ 38201 < r) :
    gain 38201 (r*q) q < 0 := by
  unfold gain
  rcases hr with h|h
  · have hq := neg_of_mul_pos_right hc h.le
    linarith
  · have hq := pos_of_mul_pos_right hc (by linarith)
    nlinarith

theorem solution_hazard_cross (p o a b : ℝ)
    (hp : 0 < p) (ho : 0 < o) :
    (p^a ≤ o^b ↔ a*Real.log p ≤ b*Real.log o) := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp a) (Real.rpow_pos_of_pos ho b),
    Real.log_rpow hp,Real.log_rpow ho]

theorem solution_female_hazard_order :
    (1/2:ℝ)^(211/100:ℝ) < (1/2:ℝ)^(90/100:ℝ) :=
  (Real.rpow_lt_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).mpr (by norm_num)

theorem solution_cohorts_partition :
    ∀ x ∈ ([(199885), (322140), (186283), (-376641), (233047), (293647), (201825), (270335), (766758), (177590), (199170), (128741), (258399), (235853), (243136), (159009), (236383), (160358), (255203), (211747), (899626)] : List ℝ), x < 0 ∨ 38201 < x := by
  norm_num

end BioProblems.Proofs.CemiplimabSigns
