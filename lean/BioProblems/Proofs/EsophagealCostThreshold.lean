import BioProblems.Statements.EsophagealCostThreshold
open BioProblems.Statements.EsophagealCostThreshold

namespace BioProblems.Proofs.EsophagealCostThreshold

/- PMC10657759 · Economic analysis, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10657759/ -/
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

theorem solution_initial_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_initial0 w ↔ (0) ≤ w ∧ w ≤ (488181/23) := by
  unfold best_initial0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_initial_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_initial1 w ↔ (488181/23) ≤ w := by
  unfold best_initial1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_opposite_decisions (c e : ℝ)
    (hc : 976361/100 ≤ c ∧ c ≤ 976363/100) (he : 45/100 ≤ e ∧ e ≤ 47/100) :
    gain (38253/2) c e < 0 ∧ 0 < gain 38253 c e := by
  unfold gain
  constructor <;> linarith

theorem solution_rounding :
    (455:ℝ)/1000 < 976362/2106209 ∧ (976362:ℝ)/2106209 < 465/1000 ∧
    (976362:ℝ)/100/(976362/2106209) = 2106209/100 := by norm_num

theorem solution_price_switch :
    (1792886:ℝ)/100 < 38253/2 ∧ (38253:ℝ)/2 < 1949548/100 ∧
    (1244571:ℝ)/100 < 12751 ∧ 12751 < (1322902:ℝ)/100 := by norm_num

theorem solution_point_vs_frequency :
    (38253:ℝ)/2 < 2066267/100 ∧ (1:ℝ)/2 < 515/1000 := by norm_num

end BioProblems.Proofs.EsophagealCostThreshold
