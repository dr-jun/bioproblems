import BioProblems.Statements.KoreanRhythmChoices
open BioProblems.Statements.KoreanRhythmChoices

namespace BioProblems.Proofs.KoreanRhythmChoices

/- PMC6881713 · Effectiveness, cost-effectiveness and Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6881713/ -/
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

theorem solution_rate_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate0 w ↔ False := by
  unfold best_rate0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rate_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate1 w ↔ (0) ≤ w := by
  unfold best_rate1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_rate_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate2 w ↔ False := by
  unfold best_rate2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rate_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate3 w ↔ False := by
  unfold best_rate3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rate_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate4 w ↔ False := by
  unfold best_rate4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rate_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate5 w ↔ False := by
  unfold best_rate5 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rate_6 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate6 w ↔ False := by
  unfold best_rate6 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rate_7 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate7 w ↔ False := by
  unfold best_rate7 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rate_8 (w : ℝ) (_hw : 0 ≤ w) :
    best_rate8 w ↔ False := by
  unfold best_rate8 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rhythm_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_rhythm0 w ↔ (0) ≤ w ∧ w ≤ (543) := by
  unfold best_rhythm0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_rhythm_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_rhythm1 w ↔ (543) ≤ w := by
  unfold best_rhythm1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_rhythm_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_rhythm2 w ↔ False := by
  unfold best_rhythm2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rhythm_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_rhythm3 w ↔ False := by
  unfold best_rhythm3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rhythm_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_rhythm4 w ↔ False := by
  unfold best_rhythm4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_rhythm_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_rhythm5 w ↔ False := by
  unfold best_rhythm5 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_together0 w ↔ False := by
  unfold best_together0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_together1 w ↔ (0) ≤ w := by
  unfold best_together1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_together_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_together2 w ↔ False := by
  unfold best_together2 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_together3 w ↔ False := by
  unfold best_together3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_together4 w ↔ False := by
  unfold best_together4 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_together5 w ↔ False := by
  unfold best_together5 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_6 (w : ℝ) (_hw : 0 ≤ w) :
    best_together6 w ↔ False := by
  unfold best_together6 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_7 (w : ℝ) (_hw : 0 ≤ w) :
    best_together7 w ↔ False := by
  unfold best_together7 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_8 (w : ℝ) (_hw : 0 ≤ w) :
    best_together8 w ↔ False := by
  unfold best_together8 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_9 (w : ℝ) (_hw : 0 ≤ w) :
    best_together9 w ↔ False := by
  unfold best_together9 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_10 (w : ℝ) (_hw : 0 ≤ w) :
    best_together10 w ↔ False := by
  unfold best_together10 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_11 (w : ℝ) (_hw : 0 ≤ w) :
    best_together11 w ↔ False := by
  unfold best_together11 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_12 (w : ℝ) (_hw : 0 ≤ w) :
    best_together12 w ↔ False := by
  unfold best_together12 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_13 (w : ℝ) (_hw : 0 ≤ w) :
    best_together13 w ↔ False := by
  unfold best_together13 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_together_14 (w : ℝ) (_hw : 0 ≤ w) :
    best_together14 w ↔ False := by
  unfold best_together14 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim


theorem solution_negative_icer_counter :
    (4376:ℝ)/(-2) < 30000 ∧ gain 30000 4376 (-2) < 0 ∧
    (4780:ℝ)/(-1) < 30000 ∧ gain 30000 4780 (-1) < 0 := by norm_num [gain]

theorem solution_negative_icer_corrected (w c e : ℝ) (hw : 0 ≤ w)
    (hc : 0 < c) (he : e ≤ 0) : gain w c e < 0 :=
  sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hw he) hc)

theorem solution_betaxolol_counter (c e i : ℝ) (hc : c ≤ -88)
    (he : 1 ≤ e ∧ e ≤ 3) (hi : -45/10 ≤ i) : c ≠ i*e := by
  have h := mul_le_mul_of_nonneg_right hi (show 0 ≤ e by linarith)
  linarith

theorem solution_betaxolol_corrected : ((8618:ℝ)-8707)/(14-12) = -89/2 := by norm_num

theorem solution_identification (q c a r : ℝ) (hq : 0 < q)
    (hp : 0 < a-r) (hu : 0 < a+r) (h : a-r ≤ c/q ∧ c/q ≤ a+r) :
    c/(a+r) ≤ q ∧ q ≤ c/(a-r) := by
  rw [le_div_iff₀ hq,div_le_iff₀ hq] at h
  rw [div_le_iff₀ hu,le_div_iff₀ hp]
  constructor <;> nlinarith

theorem solution_tied_effect_reversal :
    gain 30000 9704 15 < gain 30000 7208 15 ∧
    gain 30000 7208 (14417/973) < gain 30000 9704 (19407/1277) := by norm_num [gain]

theorem solution_refined_bounds (cq cp eq ep : ℝ)
    (hq : 14415/2 ≤ cq) (hp : cp ≤ 19409/2)
    (qe : eq ≤ 14417/973) (pe : 19407/1277 ≤ ep) :
    gain 30000 cq eq < gain 30000 cp ep := by
  unfold gain
  linarith

theorem solution_rate_counter (w : ℝ) (hw : 0 ≤ w) :
    gain w 13084 10 < gain w 8707 12 ∧ gain w 13487 11 < gain w 8707 12 := by
  unfold gain
  constructor <;> linarith

end BioProblems.Proofs.KoreanRhythmChoices
