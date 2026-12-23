import BioProblems.Statements.SmallCellImagingShift
open BioProblems.Statements.SmallCellImagingShift

namespace BioProblems.Proofs.SmallCellImagingShift

/- PMC12162963 · Survival distributions, adverse event disutilities, Table 1 and 3, Scenario analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC12162963/ -/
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
    best_case0x0 w ↔ (0) ≤ w ∧ w ≤ (31300) := by
  unfold best_case0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case0x1 w ↔ (31300) ≤ w := by
  unfold best_case0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x0 w ↔ (0) ≤ w ∧ w ≤ (350531/9) := by
  unfold best_case1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case1x1 w ↔ (350531/9) ≤ w := by
  unfold best_case1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x0 w ↔ (0) ≤ w ∧ w ≤ (817991/27) := by
  unfold best_case2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_case2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_case2x1 w ↔ (817991/27) ≤ w := by
  unfold best_case2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_disutility (n : ℕ) (p q d : Fin n → ℝ) :
    (∑ i, p i * d i) - (∑ i, q i * d i) = ∑ i, (p i-q i)*d i := by
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem solution_logistic_counter :
    (1:ℝ)/(1+(-75/100)*1) > 1 ∧ (1:ℝ)/(1+(-94/100)*1) > 1 ∧
    ¬ (0:ℝ) < -27/100 := by norm_num

theorem solution_reparameterize (s x : ℝ) (hx : 0 ≤ x) :
    0 < Real.exp s ∧ 0 < 1/(1+Real.exp s*x) ∧ 1/(1+Real.exp s*x) ≤ 1 := by
  have h := mul_nonneg (Real.exp_pos s).le hx
  refine ⟨Real.exp_pos s,by positivity,?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 1+Real.exp s*x)]
  linarith

theorem solution_imaging (a q : ℝ) :
    (0 ≤ gain 37765 (845091/100+a) q ↔ a ≤ 37765*q-845091/100) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario_box (q : ℝ) (h : 265/1000 ≤ q ∧ q ≤ 275/1000) :
    0 < gain 37765 (845092/100) q ∧ gain 37765 (1051592/100) q < 0 ∧
    0 < gain 37765 (817992/100) q ∧ gain (37765/3) (817990/100) q < 0 := by
  unfold gain
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.SmallCellImagingShift
