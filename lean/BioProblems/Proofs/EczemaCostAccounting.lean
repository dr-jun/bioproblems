import BioProblems.Statements.EczemaCostAccounting
open BioProblems.Statements.EczemaCostAccounting

namespace BioProblems.Proofs.EczemaCostAccounting

/- PMC11557786 · Model structure, ICER definition, Tables 5–6 and scenario analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11557786/ -/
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

theorem solution_moderate_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_moderate0 w ↔ (0) ≤ w ∧ w ≤ (818000) := by
  unfold best_moderate0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_moderate_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_moderate1 w ↔ (818000) ≤ w := by
  unfold best_moderate1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_allCase_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_allCase0 w ↔ (0) ≤ w ∧ w ≤ (25958750/17) := by
  unfold best_allCase0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_allCase_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_allCase1 w ↔ (25958750/17) ≤ w := by
  unfold best_allCase1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_details_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_details0 w ↔ (0) ≤ w ∧ w ≤ (25489250/17) := by
  unfold best_details0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_details_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_details1 w ↔ (25489250/17) ≤ w := by
  unfold best_details1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_parts_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_parts0 w ↔ (0) ≤ w ∧ w ≤ (6452500/7) := by
  unfold best_parts0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_parts_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_parts1 w ↔ (6452500/7) ≤ w := by
  unfold best_parts1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_partsAll_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_partsAll0 w ↔ (0) ≤ w ∧ w ≤ (30115000/17) := by
  unfold best_partsAll0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_partsAll_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_partsAll1 w ↔ (30115000/17) ≤ w := by
  unfold best_partsAll1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_acquisition :
    (12553:ℝ)+62332+160277+275724 ≠ 501886 ∧
    (12553:ℝ)+62332+160277+275724 = 510886 ∧
    (121195:ℝ)+2845=124040 := by norm_num

theorem solution_residuals :
    (510886:ℝ)+124040=634926 ∧ (485476:ℝ)+125494+11051=622021 ∧
    (338354:ℝ)+111446=449800 ∧ (189988:ℝ)+127844+11508=329340 ∧
    (758967:ℝ)-634926=124041 ∧ (747515:ℝ)-622021=125494 ∧
    (561245:ℝ)-449800=111445 ∧ (457410:ℝ)-329340=128070 ∧
    (561245:ℝ)-457410 ≠ 550303-448346 := by norm_num

theorem solution_accounting (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hs : a+b ≤ 1)
    (hq : 0.067 ≤ q) :
    0 < 5000000*q-(a*103835+b*101957+(1-a-b)*120460) := by linarith

theorem solution_moderate_sums (a q : ℝ) (ha : 0 ≤ a) (hq : 0.013 ≤ q) :
    0 < 5000000*q-(a*11452+(1-a)*12905) := by linarith

theorem solution_secondary :
    (677832:ℝ)<5000000 ∧ (1389374:ℝ)<5000000 ∧
    (4192646:ℝ)<5000000 ∧ (4048435:ℝ)<5000000 := by norm_num

end BioProblems.Proofs.EczemaCostAccounting
