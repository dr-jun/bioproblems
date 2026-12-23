import BioProblems.Statements.LiverGradeUtilityShift
open BioProblems.Statements.LiverGradeUtilityShift

namespace BioProblems.Proofs.LiverGradeUtilityShift

/- PMC11585044 · Partitioned survival model and ICER calculation, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11585044/ -/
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

theorem solution_grade0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade0x0 w ↔ (0) ≤ w ∧ w ≤ (8340000/239) := by
  unfold best_grade0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade0x1 w ↔ (8340000/239) ≤ w := by
  unfold best_grade0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade1x0 w ↔ (0) ≤ w ∧ w ≤ (232280/7) := by
  unfold best_grade1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade1x1 w ↔ (232280/7) ≤ w := by
  unfold best_grade1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade2x0 w ↔ (0) ≤ w ∧ w ≤ (14492000/1053) := by
  unfold best_grade2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade2x1 w ↔ (14492000/1053) ≤ w := by
  unfold best_grade2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade3x0 w ↔ (0) ≤ w ∧ w ≤ (4170000/61) := by
  unfold best_grade3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade3x1 w ↔ (4170000/61) ≤ w := by
  unfold best_grade3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade4x0 w ↔ (0) ≤ w ∧ w ≤ (5807000/99) := by
  unfold best_grade4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade4x1 w ↔ (5807000/99) ≤ w := by
  unfold best_grade4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade5x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade5x0 w ↔ (0) ≤ w ∧ w ≤ (14492000/793) := by
  unfold best_grade5x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_grade5x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_grade5x1 w ↔ (14492000/793) ≤ w := by
  unfold best_grade5x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_year0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x0 w ↔ (0) ≤ w ∧ w ≤ (8340000/173) := by
  unfold best_year0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x1 w ↔ (8340000/173) ≤ w := by
  unfold best_year0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1x0 w ↔ (0) ≤ w ∧ w ≤ (11614000/293) := by
  unfold best_year1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1x1 w ↔ (11614000/293) ≤ w := by
  unfold best_year1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2x0 w ↔ (0) ≤ w ∧ w ≤ (3623000/293) := by
  unfold best_year2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2x1 w ↔ (3623000/293) ≤ w := by
  unfold best_year2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_weight (a b f g u v : ℝ) :
    (u*a+v*b) - (u*f+v*g) = v*((a+b)-(f+g)) + (u-v)*(a-f) := by ring

theorem solution_crossing (x : ℝ) :
    (0 ≤ gain 36780 8340 ((239*(1-x)+122*x)/1000) ↔ x ≤ 7507/71721) ∧
    (0 ≤ gain 36780 11614 ((350*(1-x)+198*x)/1000) ↔ x ≤ 31475/139764) ∧
    (0 ≤ gain 36780 14492 ((1053*(1-x)+793*x)/1000) ↔ x ≤ 1211867/478140) := by
  unfold gain
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith

theorem solution_crossing_order :
    (0:ℝ) < 7507/71721 ∧ (7507:ℝ)/71721 < 31475/139764 ∧
    (31475:ℝ)/139764 < 1 ∧ (1:ℝ) < 1211867/478140 := by norm_num

theorem solution_nonpoolability (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    8341 < x*11613+(1-x)*14491 ∧ 240/1000 < x*(349/1000)+(1-x)*(1052/1000) := by
  constructor <;> linarith

theorem solution_separate_weights (p q a b c d : ℝ) :
    (p*a+(1-p)*b)-(q*c+(1-q)*d) =
      p*(a-c)+(1-p)*(b-d)+(p-q)*(c-d) := by ring

end BioProblems.Proofs.LiverGradeUtilityShift
