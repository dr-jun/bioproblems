import BioProblems.Statements.BuprenorphineRetention
open BioProblems.Statements.BuprenorphineRetention

namespace BioProblems.Proofs.BuprenorphineRetention

/- PMC10500382 · Cost-effectiveness analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10500382/ -/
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

theorem solution_ret0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret0x0 w ↔ (0) ≤ w ∧ w ≤ (6363000/323) := by
  unfold best_ret0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ret0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret0x1 w ↔ (6363000/323) ≤ w := by
  unfold best_ret0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ret0x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret0x2 w ↔ False := by
  unfold best_ret0x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_ret1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret1x0 w ↔ (0) ≤ w ∧ w ≤ (5197000/319) := by
  unfold best_ret1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ret1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret1x1 w ↔ (23000) ≤ w := by
  unfold best_ret1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ret1x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret1x2 w ↔ (5197000/319) ≤ w ∧ w ≤ (23000) := by
  unfold best_ret1x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ret2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret2x0 w ↔ (0) ≤ w ∧ w ≤ (286500/11) := by
  unfold best_ret2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ret2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret2x1 w ↔ (286500/11) ≤ w ∧ w ≤ (660000/7) := by
  unfold best_ret2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ret2x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_ret2x2 w ↔ (660000/7) ≤ w := by
  unfold best_ret2x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_retention_boundary (c e : ℝ) :
    (0 < gain 100000 c e ↔ c < 100000*e) := by exact sub_pos

theorem solution_shift :
    gain 100000 4000 (-3/100) = -7000 ∧
    gain 100000 (-690) (-3/100) = -2310 ∧
    gain 100000 19800 (21/100) = 1200 ∧
    gain 100000 19800 (20/100) = 200 := by norm_num [gain]

theorem solution_retention_box (e c : ℝ) (h : 20/100 ≤ e) (h' : c ≤ 19810) :
    0 < gain 100000 c e := by unfold gain; linarith

theorem solution_life_order :
    ¬ ((2744:ℝ)/100 < 2739/100) ∧ (2739:ℝ)/100-2744/100 = -5/100 := by norm_num

theorem solution_retention_rounding :
    ((83:ℝ)-29)/29 ≠ 191/100 ∧
    (285:ℝ)/10 < 286/10 ∧ (286:ℝ)/10 < 295/10 ∧
    (825:ℝ)/10 < (286/10)*(291/100) ∧ (286:ℝ)/10*(291/100) < 835/10 := by norm_num

end BioProblems.Proofs.BuprenorphineRetention
