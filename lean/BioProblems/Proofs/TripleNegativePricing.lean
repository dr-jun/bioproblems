import BioProblems.Statements.TripleNegativePricing
open BioProblems.Statements.TripleNegativePricing

namespace BioProblems.Proofs.TripleNegativePricing

/- PMC10308729 · Base-case analysis, Table 2, supplementary eTable 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10308729/ -/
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

theorem solution_all_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_all0 w ↔ (0) ≤ w ∧ w ≤ (48839500/39) := by
  unfold best_all0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_all_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_all1 w ↔ (48839500/39) ≤ w := by
  unfold best_all1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_noBM_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_noBM0 w ↔ (0) ≤ w ∧ w ≤ (3099490000/2633) := by
  unfold best_noBM0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_noBM_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_noBM1 w ↔ (3099490000/2633) ≤ w := by
  unfold best_noBM1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario0a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario0a0 w ↔ (0) ≤ w ∧ w ≤ (11156150/7) := by
  unfold best_scenario0a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario0a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario0a1 w ↔ (11156150/7) ≤ w := by
  unfold best_scenario0a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario1a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario1a0 w ↔ (0) ≤ w ∧ w ≤ (7347575/6) := by
  unfold best_scenario1a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario1a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario1a1 w ↔ (7347575/6) ≤ w := by
  unfold best_scenario1a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario2a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario2a0 w ↔ (0) ≤ w ∧ w ≤ (3686500/3) := by
  unfold best_scenario2a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario2a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario2a1 w ↔ (3686500/3) ≤ w := by
  unfold best_scenario2a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario3a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario3a0 w ↔ (0) ≤ w ∧ w ≤ (1133900) := by
  unfold best_scenario3a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario3a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario3a1 w ↔ (1133900) ≤ w := by
  unfold best_scenario3a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario4a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario4a0 w ↔ (0) ≤ w ∧ w ≤ (1190100) := by
  unfold best_scenario4a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario4a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario4a1 w ↔ (1190100) ≤ w := by
  unfold best_scenario4a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario5a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario5a0 w ↔ (0) ≤ w ∧ w ≤ (25712500/23) := by
  unfold best_scenario5a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario5a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario5a1 w ↔ (25712500/23) ≤ w := by
  unfold best_scenario5a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario6a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario6a0 w ↔ (0) ≤ w ∧ w ≤ (1704275/2) := by
  unfold best_scenario6a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario6a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario6a1 w ↔ (1704275/2) ≤ w := by
  unfold best_scenario6a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario7a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario7a0 w ↔ (0) ≤ w ∧ w ≤ (23005700/23) := by
  unfold best_scenario7a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario7a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario7a1 w ↔ (23005700/23) ≤ w := by
  unfold best_scenario7a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario8a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario8a0 w ↔ (0) ≤ w ∧ w ≤ (12919000/23) := by
  unfold best_scenario8a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario8a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario8a1 w ↔ (12919000/23) ≤ w := by
  unfold best_scenario8a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario9a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario9a0 w ↔ (0) ≤ w ∧ w ≤ (3214700/23) := by
  unfold best_scenario9a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_scenario9a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_scenario9a1 w ↔ (3214700/23) ≤ w := by
  unfold best_scenario9a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_total_discount (s : ℝ) :
    (0 ≤ gain 150000 (293037-s) (234/1000) ↔ 257937 ≤ s) ∧
    (0 ≤ gain 150000 (309949-s) (2633/10000) ↔ 270454 ≤ s) := by
  unfold gain
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_high_discount (c e : ℝ) (h : c ≤ 32148) (j : 22/100 ≤ e) :
    0 < gain 150000 c e := by
  unfold gain
  linarith

theorem solution_eq1_counter :
    (1:ℚ) - 1 / (1/2) = -1 ∧ (1:ℚ) - (1/2) / 1 = 1/2 := by norm_num

theorem solution_eq1_negative (prev now : ℝ) (h : 0 < now) (h' : now < prev) :
    1 - prev/now < 0 := by
  have : 1 < prev/now := (lt_div_iff₀ h).mpr (by simpa using h')
  linarith

theorem solution_eq1_condition (prev now p : ℝ) (hp : 0 < prev)
    (hn : 0 ≤ now) (hd : now ≤ prev) :
    (prev*(1-p) = now ↔ p = 1-now/prev) ∧
    0 ≤ 1-now/prev ∧ 1-now/prev ≤ 1 := by
  constructor
  · rw [show (p = 1-now/prev) ↔ 1-p = now/prev by constructor <;> intro h <;> linarith,eq_div_iff hp.ne']
    constructor <;> intro h <;> linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr hd), sub_le_self _ (div_nonneg hn hp.le)⟩

theorem solution_eq1_telescope (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1-(1-b/a))*(1-(1-c/b)) = c/a := by field_simp; ring

theorem solution_scale_counter :
    1 - Real.exp (-2) > 1 - Real.exp (-(1/2)) := by
  have h : Real.exp (-2) < Real.exp (-(1/2)) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

theorem solution_scale (H₀ H₁ : ℝ) (h : H₀ ≤ H₁) :
    1 - Real.exp (-H₁)/Real.exp (-H₀) = 1-Real.exp (H₀-H₁) ∧
    0 ≤ 1-Real.exp (H₀-H₁) ∧ 1-Real.exp (H₀-H₁) < 1 := by
  rw [← Real.exp_sub, show -H₁ - -H₀ = H₀-H₁ by ring]
  exact ⟨rfl,sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)),sub_lt_self _ (Real.exp_pos _)⟩

end BioProblems.Proofs.TripleNegativePricing
