import BioProblems.Statements.ArthritisBiosimilarSequence
open BioProblems.Statements.ArthritisBiosimilarSequence

namespace BioProblems.Proofs.ArthritisBiosimilarSequence

/- PMC11208978 · Model inputs, QALY mapping, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11208978/ -/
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

theorem solution_life_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_life0 w ↔ False := by
  unfold best_life0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_life_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_life1 w ↔ False := by
  unfold best_life1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_life_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_life2 w ↔ (0) ≤ w := by
  unfold best_life2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_disability (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 3) :
    23/100 ≤ 74/100-17/100*y ∧ 74/100-17/100*y ≤ 74/100-17/100*x ∧
    74/100-17/100*x ≤ 74/100 := by
  constructor
  · linarith
  constructor <;> linarith

theorem solution_break_even (w premium : ℝ) :
    (0 ≤ gain w (145419+premium-152326) ((1555-1535)/100) ↔ premium ≤ 6907+w/5) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_both (w : ℝ) (hw : 0 ≤ w) :
    0 < gain w (-2306) (53/100) ∧ gain w (-2306) (53/100) < gain w (-9213) (73/100) := by
  unfold gain
  constructor <;> linarith

end BioProblems.Proofs.ArthritisBiosimilarSequence
