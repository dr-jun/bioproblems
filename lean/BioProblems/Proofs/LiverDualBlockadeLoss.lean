import BioProblems.Statements.LiverDualBlockadeLoss
open BioProblems.Statements.LiverDualBlockadeLoss

namespace BioProblems.Proofs.LiverDualBlockadeLoss

/- PMC12545015 · Partitioned survival, adverse events and subgroup analysis, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12545015/ -/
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

theorem solution_reg0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg0x0 w ↔ (0) ≤ w := by
  unfold best_reg0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_reg0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg0x1 w ↔ False := by
  unfold best_reg0x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_reg1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg1x0 w ↔ (0) ≤ w := by
  unfold best_reg1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_reg1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg1x1 w ↔ False := by
  unfold best_reg1x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_reg2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg2x0 w ↔ (0) ≤ w := by
  unfold best_reg2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_reg2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg2x1 w ↔ False := by
  unfold best_reg2x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_reg3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg3x0 w ↔ (0) ≤ w := by
  unfold best_reg3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_reg3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_reg3x1 w ↔ False := by
  unfold best_reg3x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim


theorem solution_year0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x0 w ↔ (0) ≤ w := by
  unfold best_year0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x1 w ↔ False := by
  unfold best_year0x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_year1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1x0 w ↔ (0) ≤ w := by
  unfold best_year1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1x1 w ↔ False := by
  unfold best_year1x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_year2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2x0 w ↔ (0) ≤ w := by
  unfold best_year2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2x1 w ↔ False := by
  unfold best_year2x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_year3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year3x0 w ↔ (0) ≤ w := by
  unfold best_year3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year3x1 w ↔ False := by
  unfold best_year3x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim


theorem solution_hazard_order (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → p^a ≤ q^b) ↔ b ≤ a := by
  constructor
  · intro h
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one (show (0:ℝ) < 1/2 by norm_num)
      (by norm_num)).mp (h (1/2) (1/2) (by norm_num) le_rfl (by norm_num))
  · intro h p q hp hq hu
    exact (Real.rpow_le_rpow hp hq ha).trans
      (Real.rpow_le_rpow_of_exponent_ge' (hp.trans hq) hu hb h)

theorem solution_asian_order_counter :
    (1/2:ℝ)^(77/100:ℝ) < (1/2:ℝ)^(71/100:ℝ) := by
  exact (Real.rpow_lt_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).mpr
    (by norm_num)

theorem solution_ratio_collision (u c x y d : ℝ)
    (hu : 175766 ≤ u) (hc : c ≤ 143183) (hd : 0 ≤ d ∧ d ≤ 7/100)
    (h : x - y ≤ 1/100) (hx : u=x*d) (hy : c=y*d) : False := by
  nlinarith [mul_le_mul_of_nonneg_right h hd.1]

theorem solution_ratios :
    (17576667:ℝ)/100/(-6/100) = -5858889/2 ∧
    (14318193:ℝ)/100/(-6/100) = -4772731/2 ∧
    (17143482:ℝ)/100/(-11/100) = -17143482/11 ∧
    (14750514:ℝ)/100/(-11/100) = -14750514/11 ∧
    (119:ℝ)/100-130/100=116/100-127/100 := by norm_num

theorem solution_scenario_counter (r d : ℝ) (hr : r ≤ 971192)
    (hd : 0 ≤ d ∧ d ≤ 12/100) : r*d < 171434 := by
  nlinarith [mul_le_mul_of_nonneg_right hr hd.1]

theorem solution_negative_slope (w c q : ℝ) (hw : 0 ≤ w) (hq : 0 < q)
    (hc : c/q < 0) : 0 < gain w c q := by
  have h := (div_lt_iff₀ hq).mp hc
  unfold gain
  linarith [mul_nonneg hw hq.le]

theorem solution_subgroup_counter :
    (-44885658:ℝ)/100 < 150000 ∧ (-50781165:ℝ)/100 < 37863 ∧
    (-103333099:ℝ)/100 < 150000 ∧ (-988283820:ℝ)/100 < 37863 := by norm_num

theorem solution_us_partition :
    ∀ x ∈ ([(88875863/50), (-42650001/20), (-22442829/50), (196518593/50), (291290349/100), (-5922781/10), (33379133/20), (-103333099/100), (192280691/100), (-8377951/100), (-10365209/100), (191074033/50), (151760187/100), (152622473/100), (156176801/100), (154511043/100), (23477743/25), (-1233436688/25), (94333663/100), (-69332681/10), (-113156043/100), (-1437241979/100), (-198310891/100), (-46948356/25), (51362383/20), (-7465887/25), (444132893/100), (-144835349/100), (66335201/20), (-80649501/100), (12976583/10)] : List ℝ), x < 0 ∨ 150000 < x := by
  norm_num


theorem solution_cn_partition :
    ∀ x ∈ ([(26467854/25), (-256863287/100), (-10156233/20), (266210693/100), (50984882/25), (-11655697/20), (25242549/25), (-49414191/5), (24788127/20), (-2592431/10), (-28241581/100), (268065789/100), (8728983/4), (25378864/25), (4677333/5), (8152777/20), (2535694/5), (-3537336299/100), (28737565), (-528829371/100), (-4719467/5), (-525134371/50), (-43536251/25), (-1580208), (34363363/20), (-22953121/50), (150973819/50), (-61962783/50), (113599233/50), (-40460169/50), (14842849/20)] : List ℝ), x < 0 ∨ 37863 < x := by
  norm_num


theorem solution_sign_split (r q w : ℝ) (h : 0 ≤ w)
    (hr : r < 0 ∨ w < r) (hq : 0 < r*q) : gain w (r*q) q < 0 := by
  unfold gain
  rcases hr with hn|hp
  · have hq' := neg_of_mul_pos_right hq hn.le
    nlinarith
  · have hq' := pos_of_mul_pos_right hq (by linarith)
    nlinarith

end BioProblems.Proofs.LiverDualBlockadeLoss
