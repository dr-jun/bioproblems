import BioProblems.Statements.DiabetesRiskAllocation
open BioProblems.Statements.DiabetesRiskAllocation

namespace BioProblems.Proofs.DiabetesRiskAllocation

/- PMC5315061 · Treatment algorithms, Table 1 and appendix sensitivity analyses · https://pmc.ncbi.nlm.nih.gov/articles/PMC5315061/ -/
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

theorem solution_countries0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries0x0 w ↔ False := by
  unfold best_countries0x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_countries0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries0x1 w ↔ (0) ≤ w := by
  unfold best_countries0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_countries1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries1x0 w ↔ False := by
  unfold best_countries1x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_countries1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries1x1 w ↔ (0) ≤ w := by
  unfold best_countries1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_countries2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries2x0 w ↔ False := by
  unfold best_countries2x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_countries2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries2x1 w ↔ (0) ≤ w := by
  unfold best_countries2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_countries3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries3x0 w ↔ False := by
  unfold best_countries3x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_countries3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries3x1 w ↔ (0) ≤ w := by
  unfold best_countries3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_countries4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries4x0 w ↔ False := by
  unfold best_countries4x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_countries4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_countries4x1 w ↔ (0) ≤ w := by
  unfold best_countries4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_india (w d e : ℝ) (hw : 0 < w) (hd : d ≤ 0) (he : 24/1000 ≤ e) :
    0 < gain w d e := by
  exact sub_pos.mpr (lt_of_le_of_lt hd (mul_pos hw (by linarith)))

theorem solution_risk_shift (w c e r : ℝ) :
    (0 < gain w (c+r) e ↔ r < w*e-c) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_inclusion (risk : ℝ) :
    (7/100 ≤ risk → 5/100 ≤ risk) ∧ (5/100 ≤ risk → 3/100 ≤ risk) := by
  constructor <;> intro h <;> linarith

theorem solution_app5row0 (w : ℝ) :
    0 ≤ gain w (-31/10) (19/500) ↔ (-1550/19) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app5row1 (w : ℝ) :
    0 ≤ gain w (2/5) (17/1000) ↔ (400/17) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app5row2 (w : ℝ) :
    0 ≤ gain w (1/2) (13/500) ↔ (250/13) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app5row3 (w : ℝ) :
    0 ≤ gain w (-26/5) (7/200) ↔ (-1040/7) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app5row4 (w : ℝ) :
    0 ≤ gain w (-41/10) (17/1000) ↔ (-4100/17) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app6row0 (w : ℝ) :
    0 ≤ gain w (-11/2) (19/500) ↔ (-2750/19) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app6row1 (w : ℝ) :
    0 ≤ gain w (-2) (17/1000) ↔ (-2000/17) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app6row2 (w : ℝ) :
    0 ≤ gain w (-23/10) (1/40) ↔ (-92) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app6row3 (w : ℝ) :
    0 ≤ gain w (-103/10) (33/1000) ↔ (-10300/33) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app6row4 (w : ℝ) :
    0 ≤ gain w (-11/2) (3/200) ↔ (-1100/3) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app7row0 (w : ℝ) :
    0 ≤ gain w (-4) (19/500) ↔ (-2000/19) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app7row1 (w : ℝ) :
    0 ≤ gain w (-1/2) (17/1000) ↔ (-500/17) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app7row2 (w : ℝ) :
    0 ≤ gain w (1/10) (1/40) ↔ (4) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app7row3 (w : ℝ) :
    0 ≤ gain w (-37/5) (17/500) ↔ (-3700/17) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app7row4 (w : ℝ) :
    0 ≤ gain w (-9/2) (2/125) ↔ (-1125/4) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app8row0 (w : ℝ) :
    0 ≤ gain w (83/10) (39/1000) ↔ (8300/39) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app8row1 (w : ℝ) :
    0 ≤ gain w (97/10) (9/500) ↔ (4850/9) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app8row2 (w : ℝ) :
    0 ≤ gain w (103/10) (27/1000) ↔ (10300/27) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app8row3 (w : ℝ) :
    0 ≤ gain w (-51/10) (9/250) ↔ (-425/3) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app8row4 (w : ℝ) :
    0 ≤ gain w (42/5) (2/125) ↔ (525) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app9row0 (w : ℝ) :
    0 ≤ gain w (253/10) (3/100) ↔ (2530/3) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app9row1 (w : ℝ) :
    0 ≤ gain w (114/5) (7/500) ↔ (11400/7) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app9row2 (w : ℝ) :
    0 ≤ gain w (61/2) (1/50) ↔ (1525) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app9row3 (w : ℝ) :
    0 ≤ gain w (127/5) (27/1000) ↔ (25400/27) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app9row4 (w : ℝ) :
    0 ≤ gain w (143/10) (7/500) ↔ (7150/7) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app10row0 (w : ℝ) :
    0 ≤ gain w (18/5) (19/1000) ↔ (3600/19) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app10row1 (w : ℝ) :
    0 ≤ gain w (7) (1/125) ↔ (875) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app10row2 (w : ℝ) :
    0 ≤ gain w (8) (3/250) ↔ (2000/3) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app10row3 (w : ℝ) :
    0 ≤ gain w (0) (3/200) ↔ (0) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app10row4 (w : ℝ) :
    0 ≤ gain w (29/10) (9/1000) ↔ (2900/9) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app11row0 (w : ℝ) :
    0 ≤ gain w (-29/10) (1/40) ↔ (-116) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app11row1 (w : ℝ) :
    0 ≤ gain w (-3/5) (3/250) ↔ (-50) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app11row2 (w : ℝ) :
    0 ≤ gain w (-1/10) (17/1000) ↔ (-100/17) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app11row3 (w : ℝ) :
    0 ≤ gain w (-26/5) (23/1000) ↔ (-5200/23) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_app11row4 (w : ℝ) :
    0 ≤ gain w (-16/5) (11/1000) ↔ (-3200/11) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_yearChoice0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice0x0 w ↔ False := by
  unfold best_yearChoice0x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice0x1 w ↔ False := by
  unfold best_yearChoice0x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice0x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice0x2 w ↔ (0) ≤ w := by
  unfold best_yearChoice0x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice0x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice0x3 w ↔ False := by
  unfold best_yearChoice0x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice0x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice0x4 w ↔ False := by
  unfold best_yearChoice0x4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice1x0 w ↔ False := by
  unfold best_yearChoice1x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice1x1 w ↔ False := by
  unfold best_yearChoice1x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice1x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice1x2 w ↔ (0) ≤ w := by
  unfold best_yearChoice1x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice1x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice1x3 w ↔ False := by
  unfold best_yearChoice1x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice1x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice1x4 w ↔ False := by
  unfold best_yearChoice1x4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice2x0 w ↔ False := by
  unfold best_yearChoice2x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice2x1 w ↔ (2800) ≤ w := by
  unfold best_yearChoice2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice2x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice2x2 w ↔ (0) ≤ w ∧ w ≤ (2800) := by
  unfold best_yearChoice2x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice2x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice2x3 w ↔ False := by
  unfold best_yearChoice2x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice2x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice2x4 w ↔ False := by
  unfold best_yearChoice2x4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice3x0 w ↔ False := by
  unfold best_yearChoice3x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice3x1 w ↔ (2550) ≤ w := by
  unfold best_yearChoice3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice3x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice3x2 w ↔ (0) ≤ w ∧ w ≤ (2550) := by
  unfold best_yearChoice3x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice3x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice3x3 w ↔ False := by
  unfold best_yearChoice3x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice3x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice3x4 w ↔ False := by
  unfold best_yearChoice3x4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice4x0 w ↔ False := by
  unfold best_yearChoice4x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice4x1 w ↔ (700) ≤ w := by
  unfold best_yearChoice4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice4x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice4x2 w ↔ (0) ≤ w ∧ w ≤ (700) := by
  unfold best_yearChoice4x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearChoice4x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice4x3 w ↔ False := by
  unfold best_yearChoice4x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearChoice4x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearChoice4x4 w ↔ (700) ≤ w ∧ w ≤ (700) := by
  unfold best_yearChoice4x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

end BioProblems.Proofs.DiabetesRiskAllocation
