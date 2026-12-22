import BioProblems.Statements.BreastLowWeibull
open BioProblems.Statements.BreastLowWeibull

namespace BioProblems.Proofs.BreastLowWeibull

/- PMC10204055 · Model structure and survival extrapolation, Tables 1 and 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10204055/ -/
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

theorem solution_low0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low0x0 w ↔ (0) ≤ w ∧ w ≤ (14922200/47) := by
  unfold best_low0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low0x1 w ↔ (14922200/47) ≤ w := by
  unfold best_low0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low1x0 w ↔ (0) ≤ w ∧ w ≤ (6016350/17) := by
  unfold best_low1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low1x1 w ↔ (6016350/17) ≤ w := by
  unfold best_low1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low2x0 w ↔ (0) ≤ w ∧ w ≤ (779476/3) := by
  unfold best_low2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low2x1 w ↔ (779476/3) ≤ w := by
  unfold best_low2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low3x0 w ↔ (0) ≤ w ∧ w ≤ (14922200/53) := by
  unfold best_low3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low3x1 w ↔ (14922200/53) ≤ w := by
  unfold best_low3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low4x0 w ↔ (0) ≤ w ∧ w ≤ (14922200/63) := by
  unfold best_low4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low4x1 w ↔ (14922200/63) ≤ w := by
  unfold best_low4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low5x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low5x0 w ↔ (0) ≤ w ∧ w ≤ (3730550/17) := by
  unfold best_low5x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low5x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low5x1 w ↔ (3730550/17) ≤ w := by
  unfold best_low5x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low6x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low6x0 w ↔ (0) ≤ w ∧ w ≤ (9269500/47) := by
  unfold best_low6x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low6x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low6x1 w ↔ (9269500/47) ≤ w := by
  unfold best_low6x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low7x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low7x0 w ↔ (0) ≤ w ∧ w ≤ (7069800/47) := by
  unfold best_low7x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low7x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low7x1 w ↔ (7069800/47) ≤ w := by
  unfold best_low7x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low8x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_low8x0 w ↔ (0) ≤ w ∧ w ≤ (3616900/47) := by
  unfold best_low8x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_low8x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_low8x1 w ↔ (3616900/47) ≤ w := by
  unfold best_low8x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_weibull_first :
    1 - Real.exp (33803/1000000) < 0 := by
  exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (by norm_num))

theorem solution_weibull_sign (old new : ℝ) (h : old < new) :
    1 - Real.exp (new-old) < 0 := by
  exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr h))

theorem solution_survival_condition (old new p : ℝ) (h : old ≤ new) :
    (Real.exp (-old) * (1-p) = Real.exp (-new) ↔ p = 1 - Real.exp (old-new)) ∧
    0 ≤ 1 - Real.exp (old-new) ∧ 1 - Real.exp (old-new) < 1 := by
  refine ⟨?_,sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)),sub_lt_self _ (Real.exp_pos _)⟩
  rw [show old - new = -new - -old by ring, Real.exp_sub,
    show (p = 1 - Real.exp (-new) / Real.exp (-old)) ↔
      1-p = Real.exp (-new) / Real.exp (-old) by constructor <;> intro u <;> linarith,
    eq_div_iff (Real.exp_pos _).ne', mul_comm]

theorem solution_loglogistic (old new : ℝ) (h0 : 0 ≤ old) (h : old ≤ new) :
    0 ≤ 1-(1+old)/(1+new) ∧ 1-(1+old)/(1+new) < 1 ∧
    (1/(1+old))*(1-(1-(1+old)/(1+new))) = 1/(1+new) := by
  have hp : 0 < 1 + old := by linarith
  have hq : 0 < 1 + new := by linarith
  refine ⟨sub_nonneg.mpr ((div_le_one hq).mpr (by linarith)), sub_lt_self _ (div_pos hp hq), ?_⟩
  rw [sub_sub_cancel]
  field_simp

theorem solution_health (w c e : ℝ) (hw : 0 < w) :
    e-c/w = gain w c e/w ∧ (0 ≤ e-c/w ↔ 0 ≤ gain w c e) := by
  have h : e-c/w = gain w c e/w := by unfold gain; field_simp
  rw [h]
  simp [le_div_iff₀ hw]

theorem solution_tiny_deficit :
    gain 150000 70698 (47/100) = -198 ∧ (47:ℝ)/100 - 70698/150000 = -33/25000 := by
  norm_num [gain]

end BioProblems.Proofs.BreastLowWeibull
