import BioProblems.Statements.RenalSixStrategy
open BioProblems.Statements.RenalSixStrategy

namespace BioProblems.Proofs.RenalSixStrategy

/- PMC8458866 · Model structure, Table 2, Supplement eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8458866/ -/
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
    best_case0x0 w ↔ (0) ≤ w ∧ w ≤ (3170008/39) := by
  unfold best_case0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x1 w ↔ False := by
  unfold best_case0x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case0x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x2 w ↔ False := by
  unfold best_case0x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case0x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x3 w ↔ False := by
  unfold best_case0x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case0x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x4 w ↔ (3170008/39) ≤ w ∧ w ≤ (21309373/47) := by
  unfold best_case0x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case0x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x5 w ↔ (21309373/47) ≤ w := by
  unfold best_case0x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x0 w ↔ False := by
  unfold best_case1x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x1 w ↔ False := by
  unfold best_case1x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case1x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x2 w ↔ False := by
  unfold best_case1x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case1x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x3 w ↔ (0) ≤ w ∧ w ≤ (4045947/22) := by
  unfold best_case1x3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case1x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x4 w ↔ (4045947/22) ≤ w ∧ w ≤ (18046687/19) := by
  unfold best_case1x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case1x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x5 w ↔ (18046687/19) ≤ w := by
  unfold best_case1x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x0 w ↔ False := by
  unfold best_case2x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x1 w ↔ False := by
  unfold best_case2x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case2x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x2 w ↔ False := by
  unfold best_case2x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case2x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x3 w ↔ (0) ≤ w ∧ w ≤ (1892915/18) := by
  unfold best_case2x3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case2x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x4 w ↔ (1892915/18) ≤ w ∧ w ≤ (9905038/17) := by
  unfold best_case2x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case2x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x5 w ↔ (9905038/17) ≤ w := by
  unfold best_case2x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x0 w ↔ False := by
  unfold best_case3x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x1 w ↔ False := by
  unfold best_case3x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case3x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x2 w ↔ False := by
  unfold best_case3x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case3x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x3 w ↔ (0) ≤ w ∧ w ≤ (3442955/41) := by
  unfold best_case3x3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case3x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x4 w ↔ (3442955/41) ≤ w ∧ w ≤ (21031102/43) := by
  unfold best_case3x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case3x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case3x5 w ↔ (21031102/43) ≤ w := by
  unfold best_case3x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x0 w ↔ False := by
  unfold best_case4x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x1 w ↔ False := by
  unfold best_case4x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case4x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x2 w ↔ False := by
  unfold best_case4x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case4x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x3 w ↔ (0) ≤ w ∧ w ≤ (3529318/43) := by
  unfold best_case4x3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case4x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x4 w ↔ (3529318/43) ≤ w ∧ w ≤ (11066579/13) := by
  unfold best_case4x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case4x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case4x5 w ↔ (11066579/13) ≤ w := by
  unfold best_case4x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case5x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x0 w ↔ False := by
  unfold best_case5x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case5x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x1 w ↔ False := by
  unfold best_case5x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case5x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x2 w ↔ False := by
  unfold best_case5x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case5x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x3 w ↔ (0) ≤ w ∧ w ≤ (3688577/46) := by
  unfold best_case5x3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case5x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x4 w ↔ (3688577/46) ≤ w ∧ w ≤ (21857371/16) := by
  unfold best_case5x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case5x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case5x5 w ↔ (21857371/16) ≤ w := by
  unfold best_case5x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case6x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x0 w ↔ False := by
  unfold best_case6x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case6x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x1 w ↔ False := by
  unfold best_case6x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case6x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x2 w ↔ False := by
  unfold best_case6x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case6x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x3 w ↔ (0) ≤ w ∧ w ≤ (1108951/39) := by
  unfold best_case6x3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case6x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x4 w ↔ (1108951/39) ≤ w ∧ w ≤ (25160978/21) := by
  unfold best_case6x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case6x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case6x5 w ↔ (25160978/21) ≤ w := by
  unfold best_case6x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case7x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x0 w ↔ False := by
  unfold best_case7x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case7x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x1 w ↔ False := by
  unfold best_case7x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case7x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x2 w ↔ False := by
  unfold best_case7x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_case7x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x3 w ↔ (0) ≤ w ∧ w ≤ (5014424/11) := by
  unfold best_case7x3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case7x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x4 w ↔ (5014424/11) ≤ w ∧ w ≤ (27922151/52) := by
  unfold best_case7x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case7x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_case7x5 w ↔ (27922151/52) ≤ w := by
  unfold best_case7x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case8x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case8x0 w ↔ (0) ≤ w ∧ w ≤ (2592567/10) := by
  unfold best_case8x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case8x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case8x1 w ↔ (2592567/10) ≤ w := by
  unfold best_case8x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case9x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case9x0 w ↔ (0) ≤ w ∧ w ≤ (11915165/69) := by
  unfold best_case9x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case9x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case9x1 w ↔ (11915165/69) ≤ w := by
  unfold best_case9x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case10x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case10x0 w ↔ (0) ≤ w ∧ w ≤ (6060474/73) := by
  unfold best_case10x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case10x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case10x1 w ↔ (6060474/73) ≤ w := by
  unfold best_case10x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_cheapest_counter :
    best_case0x0 0 ∧ ¬best_case0x4 0 := by norm_num [best_case0x0,best_case0x4,gain]

theorem solution_scenario_three_inconsistent (c e i : ℝ)
    (hc : c ≤ 2217903/100) (he : 77/100 ≤ e) (hi : 30382215/1000 ≤ i) :
    c ≠ i*e := by
  have h := mul_le_mul hi he (by norm_num : (0:ℝ) ≤ 77/100) (by linarith : 0 ≤ i)
  linarith

theorem solution_scenario_three_corrected :
    ((26130372:ℝ)/100-23912470/100)/(241/100-163/100) = 1108951/39 ∧
    (1108951:ℝ)/39 ≠ 3038222/100 := by norm_num

theorem solution_horizon :
    best_case1x3 100000 ∧ best_case2x3 100000 ∧ best_case3x4 100000 ∧ best_case0x4 100000 := by
  norm_num [best_case1x3,best_case2x3,best_case3x4,best_case0x4,gain]

end BioProblems.Proofs.RenalSixStrategy
