import BioProblems.Statements.AdolescentWeightScenarios
open BioProblems.Statements.AdolescentWeightScenarios

namespace BioProblems.Proofs.AdolescentWeightScenarios

/- PMC10570871 · Economic analysis, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10570871/ -/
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

theorem solution_ten_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_ten0 w ↔ (0) ≤ w ∧ w ≤ (173025/2) := by
  unfold best_ten0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ten_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_ten1 w ↔ (173025/2) ≤ w ∧ w ≤ (2116225/2) := by
  unfold best_ten1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ten_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_ten2 w ↔ (2116225/2) ≤ w := by
  unfold best_ten2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_ten_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_ten3 w ↔ False := by
  unfold best_ten3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_ten_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_ten4 w ↔ False := by
  unfold best_ten4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_long_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_long0 w ↔ (0) ≤ w ∧ w ≤ (916200/31) := by
  unfold best_long0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_long_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_long1 w ↔ (916200/31) ≤ w ∧ w ≤ (13746200/37) := by
  unfold best_long1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_long_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_long2 w ↔ (13746200/37) ≤ w := by
  unfold best_long2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_real_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_real0 w ↔ (0) ≤ w ∧ w ≤ (690200/11) := by
  unfold best_real0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_real_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_real1 w ↔ (690200/11) ≤ w ∧ w ≤ (846470) := by
  unfold best_real1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_real_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_real2 w ↔ (846470) ≤ w := by
  unfold best_real2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_retain_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_retain0 w ↔ (0) ≤ w ∧ w ≤ (47350) := by
  unfold best_retain0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_retain_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_retain1 w ↔ (47350) ≤ w ∧ w ≤ (1034875/2) := by
  unfold best_retain1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_retain_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_retain2 w ↔ (1034875/2) ≤ w := by
  unfold best_retain2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surgery_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_surgery0 w ↔ (0) ≤ w ∧ w ≤ (173025/2) := by
  unfold best_surgery0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surgery_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_surgery1 w ↔ (173025/2) ≤ w ∧ w ≤ (444680) := by
  unfold best_surgery1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surgery_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_surgery2 w ↔ (2080500) ≤ w := by
  unfold best_surgery2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surgery_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_surgery3 w ↔ (444680) ≤ w ∧ w ≤ (2080500) := by
  unfold best_surgery3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surgery_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_surgery4 w ↔ False := by
  unfold best_surgery4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_surgery_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_surgery5 w ↔ False := by
  unfold best_surgery5 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_surgery_6 (w : ℝ) (_hw : 0 ≤ w) :
    best_surgery6 w ↔ False := by
  unfold best_surgery6 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_metformin_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_metformin0 w ↔ (0) ≤ w ∧ w ≤ (401500/7) := by
  unfold best_metformin0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_metformin_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_metformin1 w ↔ (290600) ≤ w ∧ w ≤ (2116225/2) := by
  unfold best_metformin1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_metformin_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_metformin2 w ↔ (2116225/2) ≤ w := by
  unfold best_metformin2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_metformin_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_metformin3 w ↔ (401500/7) ≤ w ∧ w ≤ (290600) := by
  unfold best_metformin3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_metformin_increment (w d q : ℝ) (h : w ≤ 150000) (g : 0 ≤ w)
    (hc : 2904 ≤ d) (hq : q ≤ 15/1000) : gain w d q < 0 := by
  unfold gain
  nlinarith [mul_le_mul_of_nonneg_left hq g]

theorem solution_reference (w : ℝ) (h : 100000 ≤ w) (u : w ≤ 150000) :
    0 < gain w 6922 (7/100) ∧ gain w 84648 (9/100) < 0 := by
  unfold gain
  constructor <;> linarith

end BioProblems.Proofs.AdolescentWeightScenarios
