import BioProblems.Statements.ArthritisUtilitySquare
open BioProblems.Statements.ArthritisUtilitySquare

namespace BioProblems.Proofs.ArthritisUtilitySquare

/- PMC8217482 · Mortality and quality of life equations 1–2, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217482/ -/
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

theorem solution_base_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_base0 w ↔ (0) ≤ w ∧ w ≤ (533240/53) := by
  unfold best_base0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_base_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_base1 w ↔ (533240/53) ≤ w := by
  unfold best_base1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_haq_curve (x y : ℝ) (hx : 0 ≤ x) (h : x < y) :
    82/100-11/100*y-7/100*y^2 < 82/100-11/100*x-7/100*x^2 := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+y by linarith)]

theorem solution_mortality_factor (h : ℝ) (ha : 0 ≤ h) (h3 : h ≤ 3) :
    1 ≤ (1.33:ℝ)^h ∧ (1.33:ℝ)^h ≤ (1.33:ℝ)^(3:ℝ) :=
  ⟨Real.one_le_rpow (by norm_num) ha,Real.rpow_le_rpow_of_exponent_le (by norm_num) h3⟩

theorem solution_rounded (c e : ℝ) (hc : c ≤ 26663) (he : 264/100 ≤ e) :
    0 < gain 10316 c e ∧ 0 < gain 30950 c e := by
  unfold gain
  constructor <;> linarith

theorem solution_compatible :
    (2655:ℝ)/1000 ≤ 26662/10036 ∧ (26662:ℝ)/10036 < 266/100 ∧
    (12255:ℝ)/1000 < 9606/1000+26662/10036 ∧
    (9606:ℝ)/1000+26662/10036 < 12265/1000 := by norm_num

theorem solution_scenario1 (w : ℝ) :
    0 ≤ gain w (27226) (123/50) ↔ (1361300/123) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario2 (w : ℝ) :
    0 ≤ gain w (27038) (279/100) ↔ (2703800/279) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario4 (w : ℝ) :
    0 ≤ gain w (6448) (23/50) ↔ (322400/23) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario5 (w : ℝ) :
    0 ≤ gain w (27631) (71/25) ↔ (690775/71) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario7 (w : ℝ) :
    0 ≤ gain w (26549) (263/100) ↔ (2654900/263) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario8 (w : ℝ) :
    0 ≤ gain w (27811) (267/100) ↔ (2781100/267) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario10 (w : ℝ) :
    0 ≤ gain w (33100) (263/100) ↔ (3310000/263) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario11 (w : ℝ) :
    0 ≤ gain w (21430) (53/20) ↔ (428600/53) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario12 (w : ℝ) :
    0 ≤ gain w (27803) (267/100) ↔ (2780300/267) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario13 (w : ℝ) :
    0 ≤ gain w (27626) (11/4) ↔ (110504/11) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario14 (w : ℝ) :
    0 ≤ gain w (19646) (137/50) ↔ (982300/137) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario15 (w : ℝ) :
    0 ≤ gain w (12237) (67/25) ↔ (305925/67) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario16 (w : ℝ) :
    0 ≤ gain w (5160) (133/50) ↔ (258000/133) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario18 (w : ℝ) :
    0 ≤ gain w (22088) (53/25) ↔ (552200/53) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario19 (w : ℝ) :
    0 ≤ gain w (33904) (359/100) ↔ (3390400/359) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario21 (w : ℝ) :
    0 ≤ gain w (26056) (1/20) ↔ (521120) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario22 (w : ℝ) :
    0 ≤ gain w (26950) (531/100) ↔ (2695000/531) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario24 (w : ℝ) :
    0 ≤ gain w (8335) (9/25) ↔ (208375/9) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario25 (w : ℝ) :
    0 ≤ gain w (18724) (29/20) ↔ (374480/29) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario26 (w : ℝ) :
    0 ≤ gain w (27098) (257/100) ↔ (2709800/257) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario27 (w : ℝ) :
    0 ≤ gain w (27585) (273/100) ↔ (919500/91) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_scenario29 (w : ℝ) :
    0 ≤ gain w (27081) (53/20) ↔ (541620/53) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_exception (c q : ℝ) (hc : 26055 ≤ c) (hq : q ≤ 6/100) :
    gain 30950 c q < 0 := by
  unfold gain
  linarith

theorem solution_insertion (w : ℝ) :
    (0 ≤ gain w 27145 (255/100) ↔ 2714500/255 ≤ w) ∧
    (0 ≤ gain w 29589 (251/100) ↔ 2958900/251 ≤ w) ∧
    (0 ≤ gain w 26978 (249/100) ↔ 2697800/249 ≤ w) := by
  unfold gain
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith

end BioProblems.Proofs.ArthritisUtilitySquare
