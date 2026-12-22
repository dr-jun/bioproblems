import BioProblems.Statements.TeenMedicationHorizons
open BioProblems.Statements.TeenMedicationHorizons

namespace BioProblems.Proofs.TeenMedicationHorizons

/- PMC10472196 · Statistical Analysis, Table 2, eMethods in Supplement 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10472196/ -/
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

theorem solution_months_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_months0 w ↔ (0) ≤ w ∧ w ≤ (2160000/7) := by
  unfold best_months0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_months_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_months1 w ↔ False := by
  unfold best_months1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_months_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_months2 w ↔ False := by
  unfold best_months2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_months_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_months3 w ↔ (2160000/7) ≤ w ∧ w ≤ (2879600) := by
  unfold best_months3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_months_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_months4 w ↔ (2879600) ≤ w := by
  unfold best_months4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_two_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_two0 w ↔ (0) ≤ w ∧ w ≤ (433000/3) := by
  unfold best_two0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_two_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_two1 w ↔ False := by
  unfold best_two1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_two_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_two2 w ↔ False := by
  unfold best_two2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_two_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_two3 w ↔ (433000/3) ≤ w ∧ w ≤ (1602875) := by
  unfold best_two3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_two_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_two4 w ↔ (1602875) ≤ w := by
  unfold best_two4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_five_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_five0 w ↔ (0) ≤ w ∧ w ≤ (3354000/59) := by
  unfold best_five0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_five_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_five1 w ↔ False := by
  unfold best_five1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_five_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_five2 w ↔ False := by
  unfold best_five2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_five_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_five3 w ↔ (3354000/59) ≤ w ∧ w ≤ (29489000/27) := by
  unfold best_five3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_five_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_five4 w ↔ (29489000/27) ≤ w := by
  unfold best_five4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_mixture :
    (2*(714:ℚ) + 5*721)/7 = 719 ∧ (2*(5052:ℚ)+5*7212)/7 < 7082 := by norm_num

theorem solution_robust_five (w : ℝ) (hw : w = 100000) :
    0 < gain w 3355 (58/1000) ∧ gain w 58977 (55/1000) < 0 := by
  subst w
  norm_num [gain]

end BioProblems.Proofs.TeenMedicationHorizons
