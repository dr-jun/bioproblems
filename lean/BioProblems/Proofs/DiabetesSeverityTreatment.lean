import BioProblems.Statements.DiabetesSeverityTreatment
open BioProblems.Statements.DiabetesSeverityTreatment

namespace BioProblems.Proofs.DiabetesSeverityTreatment

/- PMC8845022 · Cost-effectiveness analysis, Table 2, Supplement eTables 7–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8845022/ -/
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

theorem solution_cohort0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort0x0 w ↔ (0) ≤ w ∧ w ≤ (515825/11) := by
  unfold best_cohort0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort0x1 w ↔ False := by
  unfold best_cohort0x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort0x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort0x2 w ↔ (515825/11) ≤ w := by
  unfold best_cohort0x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort1x0 w ↔ (0) ≤ w ∧ w ≤ (118500/7) := by
  unfold best_cohort1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort1x1 w ↔ (118500/7) ≤ w ∧ w ≤ (38150) := by
  unfold best_cohort1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort1x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort1x2 w ↔ (38150) ≤ w := by
  unfold best_cohort1x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort2x0 w ↔ (0) ≤ w ∧ w ≤ (37140) := by
  unfold best_cohort2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort2x1 w ↔ False := by
  unfold best_cohort2x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort2x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort2x2 w ↔ (37140) ≤ w := by
  unfold best_cohort2x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort3x0 w ↔ (0) ≤ w ∧ w ≤ (99750) := by
  unfold best_cohort3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort3x1 w ↔ False := by
  unfold best_cohort3x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort3x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort3x2 w ↔ (99750) ≤ w := by
  unfold best_cohort3x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort4x0 w ↔ (0) ≤ w ∧ w ≤ (717850/41) := by
  unfold best_cohort4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort4x1 w ↔ False := by
  unfold best_cohort4x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort4x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort4x2 w ↔ (717850/41) ≤ w := by
  unfold best_cohort4x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort5x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort5x0 w ↔ False := by
  unfold best_cohort5x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort5x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort5x1 w ↔ (0) ≤ w ∧ w ≤ (6304) := by
  unfold best_cohort5x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort5x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort5x2 w ↔ (6304) ≤ w := by
  unfold best_cohort5x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort6x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort6x0 w ↔ (0) ≤ w ∧ w ≤ (1155200/97) := by
  unfold best_cohort6x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort6x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort6x1 w ↔ False := by
  unfold best_cohort6x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort6x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort6x2 w ↔ (1155200/97) ≤ w := by
  unfold best_cohort6x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort7x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort7x0 w ↔ (0) ≤ w ∧ w ≤ (188075/4) := by
  unfold best_cohort7x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort7x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort7x1 w ↔ False := by
  unfold best_cohort7x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort7x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort7x2 w ↔ (188075/4) ≤ w := by
  unfold best_cohort7x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort8x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort8x0 w ↔ (0) ≤ w ∧ w ≤ (478250/89) := by
  unfold best_cohort8x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort8x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort8x1 w ↔ False := by
  unfold best_cohort8x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort8x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort8x2 w ↔ (478250/89) ≤ w := by
  unfold best_cohort8x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort9x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort9x0 w ↔ False := by
  unfold best_cohort9x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort9x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort9x1 w ↔ False := by
  unfold best_cohort9x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort9x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort9x2 w ↔ (0) ≤ w := by
  unfold best_cohort9x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort10x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort10x0 w ↔ (0) ≤ w ∧ w ≤ (181725/52) := by
  unfold best_cohort10x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort10x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort10x1 w ↔ False := by
  unfold best_cohort10x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort10x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort10x2 w ↔ (181725/52) ≤ w := by
  unfold best_cohort10x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort11x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort11x0 w ↔ (0) ≤ w ∧ w ≤ (1719100/79) := by
  unfold best_cohort11x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_cohort11x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort11x1 w ↔ False := by
  unfold best_cohort11x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_cohort11x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_cohort11x2 w ↔ (1719100/79) ≤ w := by
  unfold best_cohort11x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_severe (d : ℝ) :
    (0 < gain 100000 29925 d ↔ 1197/4000 < d) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_uncertainty :
    gain 100000 29925 (30/100) = 75 ∧
    gain 100000 29925 (298/1000) < 0 ∧
    98940 < (100000:ℝ) ∧ (402:ℝ)/1000 < 568/1000 := by norm_num [gain]

theorem solution_mild_dominance (w : ℝ) (hw : 0 ≤ w) :
    gain w 174703 (1173/100) < gain w 166797 (1342/100) ∧
    gain w 166797 (1342/100) < gain w 163757 (1413/100) := by
  unfold gain
  constructor <;> linarith

end BioProblems.Proofs.DiabetesSeverityTreatment
