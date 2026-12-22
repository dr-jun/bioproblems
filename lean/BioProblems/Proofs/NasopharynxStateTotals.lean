import BioProblems.Statements.NasopharynxStateTotals
open BioProblems.Statements.NasopharynxStateTotals

namespace BioProblems.Proofs.NasopharynxStateTotals

/- PMC7786365 · Model structure and Base-Case Analysis, Table 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7786365/ -/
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

theorem solution_total_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_total0 w ↔ (0) ≤ w ∧ w ≤ (382199/42) := by
  unfold best_total0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_total_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_total1 w ↔ (382199/42) ≤ w := by
  unfold best_total1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_remission_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_remission0 w ↔ False := by
  unfold best_remission0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_remission_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_remission1 w ↔ (0) ≤ w := by
  unfold best_remission1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_progress_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_progress0 w ↔ (0) ≤ w ∧ w ≤ (484297/25) := by
  unfold best_progress0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_progress_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_progress1 w ↔ (484297/25) ≤ w := by
  unfold best_progress1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_additivity (w c₁ c₂ q₁ q₂ : ℝ) :
    gain w (c₁+c₂) (q₁+q₂) = gain w c₁ q₁ + gain w c₂ q₂ := by unfold gain; ring

theorem solution_split (w : ℝ) :
    gain w (382199/100) (42/100) =
      gain w (-102098/100) (17/100) + gain w (484297/100) (25/100) := by
  unfold gain
  ring

theorem solution_allocation :
    gain (3100816/100) (382199/100) (42/100) > 9200 ∧
    gain (3100816/100) (484297/100) (25/100) > 0 := by norm_num [gain]

end BioProblems.Proofs.NasopharynxStateTotals
