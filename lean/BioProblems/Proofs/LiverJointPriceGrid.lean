import BioProblems.Statements.LiverJointPriceGrid
open BioProblems.Statements.LiverJointPriceGrid

namespace BioProblems.Proofs.LiverJointPriceGrid

/- PMC13418480 · INHB and INMB equations, survival transformations, Tables 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13418480/ -/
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

theorem solution_model0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_model0x0 w ↔ (0) ≤ w ∧ w ≤ (4829239/93) := by
  unfold best_model0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_model0x1 w ↔ (4829239/93) ≤ w := by
  unfold best_model0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_model1x0 w ↔ (0) ≤ w ∧ w ≤ (4407286/83) := by
  unfold best_model1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_model1x1 w ↔ (4407286/83) ≤ w := by
  unfold best_model1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_model2x0 w ↔ (0) ≤ w ∧ w ≤ (1377538/25) := by
  unfold best_model2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_model2x1 w ↔ (1377538/25) ≤ w := by
  unfold best_model2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_model3x0 w ↔ (0) ≤ w ∧ w ≤ (1071160/31) := by
  unfold best_model3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_model3x1 w ↔ (1071160/31) ≤ w := by
  unfold best_model3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_model4x0 w ↔ (0) ≤ w ∧ w ≤ (5615333/115) := by
  unfold best_model4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_model4x1 w ↔ (5615333/115) ≤ w := by
  unfold best_model4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model5x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_model5x0 w ↔ (0) ≤ w ∧ w ≤ (3553254/91) := by
  unfold best_model5x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_model5x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_model5x1 w ↔ (3553254/91) ≤ w := by
  unfold best_model5x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_units (q c w : ℝ) (hq : 0 < q) (hw : 0 < w) :
    w*(q-c/w)=w*q-c ∧ (w < c/q ↔ q-c/w < 0) ∧
    (w = c/q ↔ w*q-c = 0) := by
  rw [lt_div_iff₀ hq,eq_div_iff hq.ne',sub_neg,lt_div_iff₀ hw]
  exact ⟨by field_simp,by rw [mul_comm w],by constructor <;> intro he <;> linarith⟩

theorem solution_boundary (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hu : x ≤ 10) (hv : y ≤ 10)
    (lower : 415591+86735*x+390699*y ≤ z)
    (upper : z ≤ 415594+86735*x+390699*y) :
    (z < 2790600) ↔
      (y ≤ 3 ∨ (y=4 ∧ x ≤ 9) ∨ (y=5 ∧ x ≤ 4)) := by omega

theorem solution_survival (s a b : ℝ) (hs : 0 < s) (hu : s ≤ 1) (h : a ≤ b) :
    s^b ≤ s^a := Real.rpow_le_rpow_of_exponent_ge hs hu h

end BioProblems.Proofs.LiverJointPriceGrid
