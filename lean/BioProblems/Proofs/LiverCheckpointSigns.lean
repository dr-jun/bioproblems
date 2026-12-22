import BioProblems.Statements.LiverCheckpointSigns
open BioProblems.Statements.LiverCheckpointSigns

namespace BioProblems.Proofs.LiverCheckpointSigns

/- PMC9343987 · Cost-effectiveness Analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9343987/ -/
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
    best_base0 w ↔ (0) ≤ w ∧ w ≤ (872025/4) := by
  unfold best_base0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_base_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_base1 w ↔ (872025/4) ≤ w := by
  unfold best_base1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub1a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub1a0 w ↔ (0) ≤ w ∧ w ≤ (17440500/79) := by
  unfold best_sub1a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub1a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub1a1 w ↔ (17440500/79) ≤ w := by
  unfold best_sub1a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub2a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub2a0 w ↔ (0) ≤ w ∧ w ≤ (22805000/123) := by
  unfold best_sub2a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub2a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub2a1 w ↔ (22805000/123) ≤ w := by
  unfold best_sub2a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub4a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub4a0 w ↔ (71081000/327) ≤ w := by
  unfold best_sub4a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub4a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub4a1 w ↔ (0) ≤ w ∧ w ≤ (71081000/327) := by
  unfold best_sub4a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub5a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub5a0 w ↔ (0) ≤ w ∧ w ≤ (18825500/93) := by
  unfold best_sub5a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub5a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub5a1 w ↔ (18825500/93) ≤ w := by
  unfold best_sub5a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub7a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub7a0 w ↔ (0) ≤ w ∧ w ≤ (268861000/1163) := by
  unfold best_sub7a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub7a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub7a1 w ↔ (268861000/1163) ≤ w := by
  unfold best_sub7a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub8a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub8a0 w ↔ (10489875/41) ≤ w := by
  unfold best_sub8a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub8a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub8a1 w ↔ (0) ≤ w ∧ w ≤ (10489875/41) := by
  unfold best_sub8a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub9a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub9a0 w ↔ (0) ≤ w ∧ w ≤ (40154500/183) := by
  unfold best_sub9a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub9a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub9a1 w ↔ (40154500/183) ≤ w := by
  unfold best_sub9a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub11a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub11a0 w ↔ (0) ≤ w ∧ w ≤ (3383100/17) := by
  unfold best_sub11a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub11a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub11a1 w ↔ (3383100/17) ≤ w := by
  unfold best_sub11a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub12a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub12a0 w ↔ (0) ≤ w ∧ w ≤ (75648000/347) := by
  unfold best_sub12a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub12a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub12a1 w ↔ (75648000/347) ≤ w := by
  unfold best_sub12a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub14a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub14a0 w ↔ (0) ≤ w ∧ w ≤ (28938500/129) := by
  unfold best_sub14a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub14a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub14a1 w ↔ (28938500/129) ≤ w := by
  unfold best_sub14a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub15a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub15a0 w ↔ (0) ≤ w ∧ w ≤ (42532500/193) := by
  unfold best_sub15a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub15a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub15a1 w ↔ (42532500/193) ≤ w := by
  unfold best_sub15a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub16a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub16a0 w ↔ (0) ≤ w ∧ w ≤ (12396000/79) := by
  unfold best_sub16a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub16a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub16a1 w ↔ (12396000/79) ≤ w := by
  unfold best_sub16a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub18a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub18a0 w ↔ (99934000/449) ≤ w := by
  unfold best_sub18a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub18a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub18a1 w ↔ (0) ≤ w ∧ w ≤ (99934000/449) := by
  unfold best_sub18a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub19a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub19a0 w ↔ (0) ≤ w ∧ w ≤ (41657000/149) := by
  unfold best_sub19a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub19a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub19a1 w ↔ (41657000/149) ≤ w := by
  unfold best_sub19a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub21a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub21a0 w ↔ (0) ≤ w ∧ w ≤ (1281000/19) := by
  unfold best_sub21a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub21a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub21a1 w ↔ (1281000/19) ≤ w := by
  unfold best_sub21a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub22a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub22a0 w ↔ (0) ≤ w ∧ w ≤ (3846000/17) := by
  unfold best_sub22a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub22a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub22a1 w ↔ (3846000/17) ≤ w := by
  unfold best_sub22a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub24a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub24a0 w ↔ (0) ≤ w ∧ w ≤ (71081000/327) := by
  unfold best_sub24a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub24a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub24a1 w ↔ (71081000/327) ≤ w := by
  unfold best_sub24a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub25a_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub25a0 w ↔ (0) ≤ w ∧ w ≤ (26851500/127) := by
  unfold best_sub25a0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sub25a_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_sub25a1 w ↔ (26851500/127) ≤ w := by
  unfold best_sub25a1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_sign_counter :
    (-83919:ℝ) / (-328/1000) > 150000 ∧
    gain 150000 (-83919) (-328/1000) = 34719 := by norm_num [gain]

theorem solution_health (w c e : ℝ) (h : 0 < w) :
    gain w c e / w = e - c/w := by
  unfold gain
  field_simp

theorem solution_inmb :
    gain 150000 69762 (32/100) = -21762 ∧
    gain 150000 69762 (316/1000) = -22362 := by norm_num [gain]

end BioProblems.Proofs.LiverCheckpointSigns
