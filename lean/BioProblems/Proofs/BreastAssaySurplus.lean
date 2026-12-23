import BioProblems.Statements.BreastAssaySurplus
open BioProblems.Statements.BreastAssaySurplus

namespace BioProblems.Proofs.BreastAssaySurplus

/- PMC10334609 · Scope and model assumptions, Tables 1–3, Results and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC10334609/ -/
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

theorem solution_genome_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_genome0 w ↔ False := by
  unfold best_genome0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_genome_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_genome1 w ↔ (0) ≤ w := by
  unfold best_genome1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_genome_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_genome2 w ↔ False := by
  unfold best_genome2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim


theorem solution_incoherent :
    gain 0 (-2375) (6/100) ≠ 2203 ∧ gain 0 (-554) (4/100) ≠ 416 ∧
    gain 0 (-2375) (6/100) = 2375 ∧ gain 0 (-554) (4/100) = 554 ∧
    gain 3281 (-2375) (6/100) = 257186/100 ∧
    gain 3281 (-554) (4/100) = 68524/100 ∧
    gain 3281 (-1821) (2/100) = 188662/100 := by norm_num [gain]

theorem solution_not_rounding (c q : ℝ) (hc : -2376 ≤ c ∧ c ≤ -2374)
    (he : 5/100 ≤ q ∧ q ≤ 7/100) :
    2204 < gain 3281 c q ∧ gain 3281 c q < 2750 := by
  unfold gain
  constructor <;> linarith

theorem solution_competing_tests (x y w : ℝ) :
    (gain w x (381/100) ≥ gain w y (379/100) ↔ x-y ≤ w/50) ∧
    (gain w x (381/100) ≥ gain w 13446 (375/100) ↔ x ≤ 13446+3*w/50) := by
  unfold gain
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_high_risk :
    (2981:ℝ)/10086 ≠ 2035/10000 ∧
    2955/10000 < (2981:ℝ)/10086 ∧ (2981:ℝ)/10086 < 2956/10000 ∧
    29/100 < (2981:ℝ)/10273 := by norm_num

theorem solution_mixture (a : ℝ) :
    (a*(75/100)+(1-a)*(288/1000) = 421/1000 ↔ a = 19/66) := by
  constructor <;> intro h <;> linarith

theorem solution_beta_mean :
    (750:ℝ)/(750+9250) = 75/1000 ∧ (242:ℝ)/(242+9758) = 242/10000 ∧
    (617:ℝ)/(617+9383) = 617/10000 ∧
    (750:ℝ)/(750+9250) ≠ 9/10 ∧ (242:ℝ)/(242+9758) ≠ 55/100 ∧
    (617:ℝ)/(617+9383) ≠ 74/100 := by norm_num

theorem solution_beta_repair (x s : ℝ) (hs : 0 < s) :
    x*s/(x*s+(1-x)*s) = x := by
  rw [show x*s+(1-x)*s=s by ring]
  exact mul_div_cancel_right₀ _ hs.ne'

theorem solution_yearGen_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearGen0 w ↔ (237500/3) ≤ w := by
  unfold best_yearGen0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearGen_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearGen1 w ↔ (0) ≤ w ∧ w ≤ (237500/3) := by
  unfold best_yearGen1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearGen_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearGen2 w ↔ False := by
  unfold best_yearGen2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

end BioProblems.Proofs.BreastAssaySurplus
