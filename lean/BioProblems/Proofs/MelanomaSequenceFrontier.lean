import BioProblems.Statements.MelanomaSequenceFrontier
open BioProblems.Statements.MelanomaSequenceFrontier

namespace BioProblems.Proofs.MelanomaSequenceFrontier

/- PMC9777106 · Multistate model, area under survival curves, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9777106/ -/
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

theorem solution_mut_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_mut0 w ↔ (1263090/7) ≤ w := by
  unfold best_mut0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_mut_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_mut1 w ↔ False := by
  unfold best_mut1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_mut_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_mut2 w ↔ False := by
  unfold best_mut2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_mut_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_mut3 w ↔ False := by
  unfold best_mut3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_mut_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_mut4 w ↔ (0) ≤ w ∧ w ≤ (1263090/7) := by
  unfold best_mut4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_wild_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_wild0 w ↔ False := by
  unfold best_wild0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_wild_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_wild1 w ↔ (806340) ≤ w := by
  unfold best_wild1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_wild_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_wild2 w ↔ (129490) ≤ w ∧ w ≤ (806340) := by
  unfold best_wild2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_wild_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_wild3 w ↔ (0) ≤ w ∧ w ≤ (129490) := by
  unfold best_wild3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_nonconvex (a b c : ℝ) (h : 136254 ≤ a) (h' : b ≤ 115961) :
    ¬ (a ≤ c ∧ c ≤ b) := by intro u;linarith

theorem solution_mixture :
    (1:ℝ)/3*(11/10)+2/3*(14/10) = 13/10 ∧
    (178726:ℝ) - (151475/3+2*190322/3) = 1353 := by norm_num

theorem solution_prune (w : ℝ) :
    gain w 178726 (13/10) < max (gain w 151475 (11/10)) (gain w 190322 (14/10)) := by
  unfold gain
  rcases le_total w 129490 with h | h
  · exact lt_of_lt_of_le (by linarith : w*(13/10)-178726 < w*(11/10)-151475) (le_max_left _ _)
  · exact lt_of_lt_of_le (by linarith : w*(13/10)-178726 < w*(14/10)-190322) (le_max_right _ _)

theorem solution_partition (t s r : ℝ) :
    s*t+r*t=(s+r)*t := by ring

theorem solution_yearMut_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearMut0 w ↔ (3789270/19) ≤ w := by
  unfold best_yearMut0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearMut_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearMut1 w ↔ False := by
  unfold best_yearMut1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearMut_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearMut2 w ↔ False := by
  unfold best_yearMut2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearMut_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearMut3 w ↔ False := by
  unfold best_yearMut3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearMut_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearMut4 w ↔ (0) ≤ w ∧ w ≤ (3789270/19) := by
  unfold best_yearMut4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearWild_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearWild0 w ↔ False := by
  unfold best_yearWild0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearWild_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearWild1 w ↔ (3870432/5) ≤ w := by
  unfold best_yearWild1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearWild_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearWild2 w ↔ (4661640/37) ≤ w ∧ w ≤ (3870432/5) := by
  unfold best_yearWild2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearWild_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearWild3 w ↔ (0) ≤ w ∧ w ≤ (4661640/37) := by
  unfold best_yearWild3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

end BioProblems.Proofs.MelanomaSequenceFrontier
