import BioProblems.Statements.LymphomaYearFrontier
open BioProblems.Statements.LymphomaYearFrontier

namespace BioProblems.Proofs.LymphomaYearFrontier

/- PMC4148552 · Cost-effectiveness, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4148552/ -/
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

theorem solution_year0a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0a0 w ↔ (0) ≤ w ∧ w ≤ (385525/3) := by
  unfold best_year0a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year0a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0a1 w ↔ (385525/3) ≤ w := by
  unfold best_year0a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year1a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1a0 w ↔ (0) ≤ w ∧ w ≤ (513050/7) := by
  unfold best_year1a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year1a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1a1 w ↔ (513050/7) ≤ w := by
  unfold best_year1a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year2a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2a0 w ↔ (0) ≤ w ∧ w ≤ (330350) := by
  unfold best_year2a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year2a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2a1 w ↔ (330350) ≤ w := by
  unfold best_year2a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year3a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year3a0 w ↔ (0) ≤ w ∧ w ≤ (3007500/23) := by
  unfold best_year3a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year3a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year3a1 w ↔ (3007500/23) ≤ w := by
  unfold best_year3a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year4a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year4a0 w ↔ (0) ≤ w ∧ w ≤ (814900/13) := by
  unfold best_year4a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year4a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year4a1 w ↔ (814900/13) ≤ w := by
  unfold best_year4a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year5a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year5a0 w ↔ (0) ≤ w ∧ w ≤ (229300/7) := by
  unfold best_year5a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year5a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year5a1 w ↔ (229300/7) ≤ w := by
  unfold best_year5a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year6a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year6a0 w ↔ (0) ≤ w ∧ w ≤ (1881200/23) := by
  unfold best_year6a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year6a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year6a1 w ↔ (1881200/23) ≤ w := by
  unfold best_year6a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year7a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year7a0 w ↔ (0) ≤ w ∧ w ≤ (333475/3) := by
  unfold best_year7a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year7a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year7a1 w ↔ (333475/3) ≤ w := by
  unfold best_year7a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_censoring (cost prob : ℝ) (h : 0 < prob) :
    (cost / prob)*prob = cost := div_mul_cancel₀ _ h.ne'

theorem solution_time_switch (w : ℝ) (hu : w ≤ 100000) :
    gain w 15421 (12/100) < 0 ∧
    (0 ≤ gain w 16298 (26/100) ↔ 814900/13 ≤ w) := by
  unfold gain
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

end BioProblems.Proofs.LymphomaYearFrontier
