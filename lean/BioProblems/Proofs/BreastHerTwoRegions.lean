import BioProblems.Statements.BreastHerTwoRegions
open BioProblems.Statements.BreastHerTwoRegions

namespace BioProblems.Proofs.BreastHerTwoRegions

/- PMC9619174 · Model inputs, Table 2 and supplementary eTable 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9619174/ -/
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

theorem solution_us_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_us0 w ↔ (0) ≤ w ∧ w ≤ (2788625/209) := by
  unfold best_us0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_us_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_us1 w ↔ (2788625/209) ≤ w := by
  unfold best_us1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_china_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_china0 w ↔ (0) ≤ w ∧ w ≤ (2046250/11) := by
  unfold best_china0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_china_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_china1 w ↔ (2046250/11) ≤ w := by
  unfold best_china1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_subgroup_counterexample : (153950:ℚ) > 150000 ∧ (57:ℚ) > 50 := by norm_num

theorem solution_subgroup_correction (delta : ℝ) (h : 0 < delta) :
    gain 150000 (153950*delta) delta < 0 ∧
    0 < gain 150000 (78234*delta) delta := by
  unfold gain
  constructor <;> linarith

theorem solution_country_gap :
    gain 150000 22309 (1672/1000) = 228491 ∧
    gain 37653 311030 (1672/1000) < -248000 := by norm_num [gain]

theorem solution_no_common_life_years (u c y : ℝ)
    (hu : u ≤ 22310) (hc : 311029 ≤ c) (hy : 0 < y)
    (hu' : 79815/10 ≤ u/y) (hc' : c/y ≤ 1112705/10) : False := by
  have h1 := (le_div_iff₀ hy).mp hu'
  have h2 := (div_le_iff₀ hy).mp hc'
  linarith

theorem solution_corrected_life_years :
    (79785:ℚ)/10 < 22309/(2796/1000) ∧ (22309:ℚ)/(2796/1000) < 79795/10 ∧
    (1112405:ℚ)/10 < 311030/(2796/1000) ∧ (311030:ℚ)/(2796/1000) < 1112415/10 := by norm_num

theorem solution_later_therapy (w : ℝ) (h : 0 ≤ w) :
    0 < gain w (-185794) (1672/1000) ∧
    (0 ≤ gain w 278967 (1672/1000) ↔ 34870875/209 ≤ w) := by
  unfold gain
  constructor
  · linarith
  · constructor <;> intro g <;> linarith

theorem solution_scenario_printing :
    (-1111215:ℚ)/10 < -185794/(1672/1000) ∧
    (-185794:ℚ)/(1672/1000) < -1111205/10 ∧
    (-185794:ℚ)/(1672/1000) ≠ -111117 := by norm_num

end BioProblems.Proofs.BreastHerTwoRegions
