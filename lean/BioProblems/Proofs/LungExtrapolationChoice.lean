import BioProblems.Statements.LungExtrapolationChoice
open BioProblems.Statements.LungExtrapolationChoice

namespace BioProblems.Proofs.LungExtrapolationChoice

/- PMC8784520 · Survival extrapolation, Measurement of effectiveness, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8784520/ -/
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

theorem solution_surv0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv0x0 w ↔ (0) ≤ w ∧ w ≤ (4554550/27) := by
  unfold best_surv0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv0x1 w ↔ (4554550/27) ≤ w := by
  unfold best_surv0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv1x0 w ↔ (0) ≤ w ∧ w ≤ (2001800/23) := by
  unfold best_surv1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv1x1 w ↔ (2001800/23) ≤ w := by
  unfold best_surv1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv2x0 w ↔ (0) ≤ w := by
  unfold best_surv2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv2x1 w ↔ False := by
  unfold best_surv2x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_surv3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv3x0 w ↔ (0) ≤ w ∧ w ≤ (172400/11) := by
  unfold best_surv3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv3x1 w ↔ (172400/11) ≤ w := by
  unfold best_surv3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv4x0 w ↔ (0) ≤ w ∧ w ≤ (98080/7) := by
  unfold best_surv4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv4x1 w ↔ (98080/7) ≤ w := by
  unfold best_surv4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv5x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv5x0 w ↔ (0) ≤ w := by
  unfold best_surv5x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_surv5x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_surv5x1 w ↔ False := by
  unfold best_surv5x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim


theorem solution_method_reversals :
    gain 100000 182182 (108/100) = -74182 ∧
    gain 100000 200180 (230/100) = 29820 ∧
    gain 100000 169648 (-12/100) = -181648 ∧
    gain 100000 3448 (22/100) = 18552 ∧
    gain 100000 4904 (35/100) = 30096 ∧
    gain 100000 1040 (-12/100) = -13040 := by norm_num [gain]

theorem solution_mixture (a b : ℝ) :
    (0 ≤ a*(-74182)+b*29820+(1-a-b)*(-181648) ↔
      181648 ≤ 107466*a+211468*b) ∧
    (0 ≤ a*18552+b*30096+(1-a-b)*(-13040) ↔
      13040 ≤ 31592*a+43136*b) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_regret :
    max (0:ℝ) (max (-74182) (max 29820 (-181648))) <
      max 0 (max 74182 (max (-29820) 181648)) ∧
    max (0:ℝ) (max (-18552) (max (-30096) 13040)) <
      max 0 (max 18552 (max 30096 (-13040))) := by norm_num [max_def]

/-- Even with a known final observed survival, two different nonincreasing
tails can both be admissible and reverse a squared prediction error ranking. -/
theorem solution_tail (a b p : ℝ) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ p) :
    ∃ x y : ℝ, (0 ≤ x ∧ x ≤ p) ∧ (0 ≤ y ∧ y ≤ p) ∧
      (a-x)^2 < (b-x)^2 ∧ (b-y)^2 < (a-y)^2 := by
  refine ⟨a,b,⟨ha,h.le.trans hb⟩,⟨ha.trans h.le,hb⟩,?_,?_⟩
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne')
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)

end BioProblems.Proofs.LungExtrapolationChoice
