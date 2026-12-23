import BioProblems.Statements.LiverAntibodyBenefit
open BioProblems.Statements.LiverAntibodyBenefit

namespace BioProblems.Proofs.LiverAntibodyBenefit

/- PMC10417160 · Economic evaluation and main outcome Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10417160/ -/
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

theorem solution_outside_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_outside0 w ↔ (0) ≤ w ∧ w ≤ (1755218/33) := by
  unfold best_outside0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_outside_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_outside1 w ↔ (1755218/33) ≤ w := by
  unfold best_outside1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_covered_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_covered0 w ↔ (0) ≤ w ∧ w ≤ (1807592/33) := by
  unfold best_covered0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_covered_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_covered1 w ↔ (1807592/33) ≤ w := by
  unfold best_covered1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_comparator_counter :
    ((10:ℝ)-4)/2 < (10-3)/2 := by norm_num

theorem solution_price_direction (x y u v p d e : ℝ) (he : 0 < e) (hd : 0 < d) :
    (((x+u*(p-d))-(y+v*(p-d)))/e < ((x+u*p)-(y+v*p))/e ↔ v < u) := by
  rw [div_lt_div_iff_of_pos_right he]
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_right h' hd.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h hd]

theorem solution_price_equality (x y u p d e : ℝ) :
    ((x+u*(p-d))-(y+u*(p-d)))/e = ((x+u*p)-(y+u*p))/e := by ring

theorem solution_needed (s : ℝ) :
    (0 ≤ gain 38334 (1755218/100-s) (33/100) ↔ 490196/100 ≤ s) ∧
    (0 ≤ gain 38334 (1807592/100-s) (33/100) ↔ 542570/100 ≤ s) := by
  unfold gain
  constructor <;> constructor <;> intro h <;> linarith

end BioProblems.Proofs.LiverAntibodyBenefit
