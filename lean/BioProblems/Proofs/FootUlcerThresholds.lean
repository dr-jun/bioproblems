import BioProblems.Statements.FootUlcerThresholds
open BioProblems.Statements.FootUlcerThresholds

namespace BioProblems.Proofs.FootUlcerThresholds

/- PMC9856772 · Economic Evaluation, Table 2, Supplement 1 eTables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9856772/ -/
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

theorem solution_five_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_five0 w ↔ (0) ≤ w ∧ w ≤ (5710000/383) := by
  unfold best_five0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_five_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_five1 w ↔ (5710000/383) ≤ w := by
  unfold best_five1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_one_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_one0 w ↔ (0) ≤ w ∧ w ≤ (28600/3) := by
  unfold best_one0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_one_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_one1 w ↔ (28600/3) ≤ w := by
  unfold best_one1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub0a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub0a0 w ↔ (0) ≤ w ∧ w ≤ (714000/37) := by
  unfold best_sub0a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub0a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub0a1 w ↔ (714000/37) ≤ w := by
  unfold best_sub0a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub1a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub1a0 w ↔ False := by
  unfold best_sub1a0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_sub1a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub1a1 w ↔ (0) ≤ w := by
  unfold best_sub1a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub2a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub2a0 w ↔ (0) ≤ w ∧ w ≤ (600500/17) := by
  unfold best_sub2a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub2a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub2a1 w ↔ (600500/17) ≤ w := by
  unfold best_sub2a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub3a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub3a0 w ↔ False := by
  unfold best_sub3a0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_sub3a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub3a1 w ↔ (0) ≤ w := by
  unfold best_sub3a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub4a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub4a0 w ↔ (0) ≤ w ∧ w ≤ (295500/19) := by
  unfold best_sub4a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub4a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub4a1 w ↔ (295500/19) ≤ w := by
  unfold best_sub4a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub5a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub5a0 w ↔ False := by
  unfold best_sub5a0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_sub5a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub5a1 w ↔ (0) ≤ w := by
  unfold best_sub5a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub6a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub6a0 w ↔ (0) ≤ w ∧ w ≤ (563000/17) := by
  unfold best_sub6a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub6a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub6a1 w ↔ (563000/17) ≤ w := by
  unfold best_sub6a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub7a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub7a0 w ↔ False := by
  unfold best_sub7a0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_sub7a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub7a1 w ↔ (0) ≤ w := by
  unfold best_sub7a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_printed_contradiction (x y : ℝ)
    (h : x ≤ 7905/10000) (g : 37385/10000 ≤ y) : 375/10000 < y-x := by linarith

theorem solution_repair (x : ℝ) : (3739/1000 - x = 37/1000 ↔ x = 3702/1000) := by
  constructor <;> intro h <;> linarith

theorem solution_smoking (e : ℝ) :
    (0 < gain 32787 1126 e ↔ 1126/32787 < e) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_robust_upper (c e : ℝ) (h : c ≤ 1202) (g : 335/10000 ≤ e) :
    0 < gain 98361 c e := by
  unfold gain
  linarith

theorem solution_noncurrent :
    gain 32787 1126 (34/1000) < 0 ∧
    0 < gain 32787 1126 (1126/32692) ∧
    335/10000 < (1126:ℝ)/32692 ∧ (1126:ℝ)/32692 < 345/10000 := by
  norm_num [gain]

end BioProblems.Proofs.FootUlcerThresholds
