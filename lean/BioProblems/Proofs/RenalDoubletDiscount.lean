import BioProblems.Statements.RenalDoubletDiscount
open BioProblems.Statements.RenalDoubletDiscount

namespace BioProblems.Proofs.RenalDoubletDiscount

/- PMC8711761 · Methods, Table 2, Supplement eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8711761/ -/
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

theorem solution_case0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x0 w ↔ (7125815/14) ≤ w := by
  unfold best_case0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x1 w ↔ (0) ≤ w ∧ w ≤ (7125815/14) := by
  unfold best_case0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x0 w ↔ (10999300/27) ≤ w := by
  unfold best_case1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x1 w ↔ (0) ≤ w ∧ w ≤ (10999300/27) := by
  unfold best_case1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x0 w ↔ (8095900/27) ≤ w := by
  unfold best_case2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x1 w ↔ (0) ≤ w ∧ w ≤ (8095900/27) := by
  unfold best_case2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x0 w ↔ (1955500/11) ≤ w := by
  unfold best_case3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x1 w ↔ (0) ≤ w ∧ w ≤ (1955500/11) := by
  unfold best_case3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x0 w ↔ (6524975/7) ≤ w := by
  unfold best_case4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x1 w ↔ (0) ≤ w ∧ w ≤ (6524975/7) := by
  unfold best_case4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case5x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x0 w ↔ (28142400/47) ≤ w := by
  unfold best_case5x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case5x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x1 w ↔ (0) ≤ w ∧ w ≤ (28142400/47) := by
  unfold best_case5x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case6x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x0 w ↔ (7173475/13) ≤ w := by
  unfold best_case6x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case6x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x1 w ↔ (0) ≤ w ∧ w ≤ (7173475/13) := by
  unfold best_case6x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case7x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x0 w ↔ (30842300/93) ≤ w := by
  unfold best_case7x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case7x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x1 w ↔ (0) ≤ w ∧ w ≤ (30842300/93) := by
  unfold best_case7x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case8x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case8x0 w ↔ (20429800/93) ≤ w := by
  unfold best_case8x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case8x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case8x1 w ↔ (0) ≤ w ∧ w ≤ (20429800/93) := by
  unfold best_case8x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case9x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case9x0 w ↔ (2455425/23) ≤ w := by
  unfold best_case9x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case9x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case9x1 w ↔ (0) ≤ w ∧ w ≤ (2455425/23) := by
  unfold best_case9x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case10x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case10x0 w ↔ (0) ≤ w := by
  unfold best_case10x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case10x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case10x1 w ↔ False := by
  unfold best_case10x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim


theorem solution_minimum_saving (s : ℝ) :
    (0 ≤ gain 150000 (2850326/10-s) (56/100) ↔ 2010326/10 ≤ s) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_duplicate_label :
    ¬ ∃ f : ℝ → ℝ, f (50/100) = 107004 ∧ f (50/100) = -7584 := by
  rintro ⟨f,h,g⟩
  linarith

theorem solution_text_price_order :
    gain 150000 (374961-170663) ((283-190)/100) < 0 ∧
    0 < gain 150000 (268152-169935) ((282-190)/100) ∧
    (163308:ℝ) < 170258 ∧ (191:ℝ)/100 < 282/100 := by norm_num [gain]

theorem solution_single_discount (w : ℝ) (h : w ≤ 150000) :
    gain w (297240-199465) (55/100) < 0 := by unfold gain; linarith

end BioProblems.Proofs.RenalDoubletDiscount
