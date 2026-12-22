import BioProblems.Statements.AnticoagulantCostMixture
open BioProblems.Statements.AnticoagulantCostMixture

namespace BioProblems.Proofs.AnticoagulantCostMixture

/- PMC9131923 · Expected and adjusted costs, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9131923/ -/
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

theorem solution_unadj_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_unadj0 w ↔ (0) ≤ w ∧ w ≤ (64625/2) := by
  unfold best_unadj0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_unadj_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_unadj1 w ↔ False := by
  unfold best_unadj1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_unadj_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_unadj2 w ↔ (64625/2) ≤ w := by
  unfold best_unadj2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_adj_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_adj0 w ↔ (0) ≤ w ∧ w ≤ (11488000/83) := by
  unfold best_adj0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_adj_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_adj1 w ↔ False := by
  unfold best_adj1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_adj_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_adj2 w ↔ (11488000/83) ≤ w := by
  unfold best_adj2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative0x0 w ↔ (0) ≤ w ∧ w ≤ (2872000/21) := by
  unfold best_relative0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative0x1 w ↔ False := by
  unfold best_relative0x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_relative0x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative0x2 w ↔ (2872000/21) ≤ w := by
  unfold best_relative0x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative1x0 w ↔ False := by
  unfold best_relative1x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_relative1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative1x1 w ↔ False := by
  unfold best_relative1x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_relative1x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative1x2 w ↔ (0) ≤ w := by
  unfold best_relative1x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative2x0 w ↔ (0) ≤ w ∧ w ≤ (3994000/61) := by
  unfold best_relative2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative2x1 w ↔ False := by
  unfold best_relative2x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_relative2x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative2x2 w ↔ (3994000/61) ≤ w := by
  unfold best_relative2x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative3x0 w ↔ (0) ≤ w := by
  unfold best_relative3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative3x1 w ↔ False := by
  unfold best_relative3x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_relative4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative4x0 w ↔ (0) ≤ w ∧ w ≤ (440500/21) := by
  unfold best_relative4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative4x1 w ↔ (440500/21) ≤ w := by
  unfold best_relative4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_relative4x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_relative4x2 w ↔ False := by
  unfold best_relative4x2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim


theorem solution_unbalanced :
    (2:ℝ)/12 + 7/21 + 2/10 = 7/10 ∧
    (2:ℝ)/12 + 7/21 + 4/10 = 9/10 ∧
    (8:ℝ)/12 + 7/21 + 4/10 = 14/10 := by norm_num

theorem solution_probability_obstruction (a b c : ℝ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    a*(2/12)+b*(7/21)+c*(2/10) < 8195/10000 := by linarith

theorem solution_wrong_range :
    (1:ℝ) < 1*(8/12)+1*(7/21)+1*(4/10) := by norm_num

theorem solution_common_mix (a b c : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ (12*a+21*b+10*c)/43 ∧ (12*a+21*b+10*c)/43 ≤ 1 ∧
    (12*a+21*a+10*a)/43 = a := by
  refine ⟨by linarith, by linarith, by ring⟩

theorem solution_reweight (l m h a b c : ℝ) (hl : l ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) :
    (l*(a/l)*12 + m*(b/m)*21 + h*(c/h)*10)/43 = (12*a+21*b+10*c)/43 := by
  field_simp

theorem solution_unadjusted_printed :
    (24923:ℝ)-28542 ≠ -3602 ∧ (24923:ℝ)-28542 = -3619 ∧
    (28542:ℝ)-39207 ≠ -10682 ∧ (28542:ℝ)-39207 = -10665 := by norm_num

theorem solution_half_rate_contradiction :
    (-7010:ℝ)-(-8219) ≠ -15230 ∧ (-7010:ℝ)-(-8219) = 1209 ∧
    (7:ℝ)/1000-50/1000 = -43/1000 := by norm_num

theorem solution_tradeoff (w : ℝ) (hw : 0 ≤ w) :
    gain w (-7010) (7/1000) < gain w (-8219) (50/1000) ∧
    (0 ≤ gain w (-881) (-42/1000) ↔ w ≤ 440500/21) := by
  unfold gain
  refine ⟨by linarith, ?_⟩
  constructor <;> intro h <;> linarith

theorem solution_rate_model (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-r*t) ∧ 1 - Real.exp (-r*t) < 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht))
  · exact sub_lt_self _ (Real.exp_pos _)

theorem solution_no_uniform_dominance :
    ¬ ((0:ℝ) ≤ -42/1000) ∧ gain 100000 (-881) (-42/1000) = -3319 ∧
    0 < gain 0 (-881) (-42/1000) := by norm_num [gain]

end BioProblems.Proofs.AnticoagulantCostMixture
