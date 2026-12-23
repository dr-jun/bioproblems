import BioProblems.Statements.HeartFailureTimeWindows
open BioProblems.Statements.HeartFailureTimeWindows

namespace BioProblems.Proofs.HeartFailureTimeWindows

/- PMC11893398 · Model construction, Costs and utilities, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11893398/ -/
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

theorem solution_window0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_window0x0 w ↔ (0) ≤ w ∧ w ≤ (10364) := by
  unfold best_window0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_window0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_window0x1 w ↔ (10364) ≤ w := by
  unfold best_window0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_window1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_window1x0 w ↔ (0) ≤ w ∧ w ≤ (9615) := by
  unfold best_window1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_window1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_window1x1 w ↔ (9615) ≤ w := by
  unfold best_window1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_window2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_window2x0 w ↔ (0) ≤ w ∧ w ≤ (9315) := by
  unfold best_window2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_window2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_window2x1 w ↔ (9315) ≤ w := by
  unfold best_window2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_window3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_window3x0 w ↔ (0) ≤ w ∧ w ≤ (300730/33) := by
  unfold best_window3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_window3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_window3x1 w ↔ (300730/33) ≤ w := by
  unfold best_window3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_cycle (r t u : ℝ) :
    1-Real.exp (-r*(t+u)) =
      (1-Real.exp (-r*t)) + Real.exp (-r*t)*(1-Real.exp (-r*u)) := by
  rw [mul_add, Real.exp_add]
  ring

theorem solution_rate_domain (r t : ℝ) :
    (0 ≤ 1-Real.exp (-r*t) ∧ 1-Real.exp (-r*t) < 1 ↔ 0 ≤ r*t) := by
  have hp := Real.exp_pos (-r*t)
  rw [sub_nonneg,Real.exp_le_one_iff]
  constructor
  · rintro ⟨h,_⟩
    linarith
  · intro h
    constructor <;> linarith

theorem solution_reporting (w : ℝ) (hw : 12741 ≤ w) :
    0 < gain w (51835/1000) (45/10000) ∧
    0 < gain w (115385/1000) (125/10000) ∧
    0 < gain w (204935/1000) (215/10000) ∧
    0 < gain w (300745/1000) (325/10000) := by
  unfold gain
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem solution_ratio_audit :
    (12346065:ℝ)/1000 * (45/10000) > 51835/1000 ∧
    (9241795:ℝ)/1000 * (125/10000) > 115385/1000 ∧
    (9355655:ℝ)/1000 * (325/10000) > 300745/1000 ∧
    (5183:ℝ)/100/(5/1000) = 10366 ∧
    (11538:ℝ)/100/(13/1000) = 115380/13 ∧
    (30074:ℝ)/100/(33/1000) = 300740/33 := by norm_num

theorem solution_aggregate (c d e f : ℝ) (he : 0 < e) (hf : 0 < f) :
    (c/e + d/f)/2 - (c+d)/(e+f) = (f-e)*(c*f-d*e)/(2*e*f*(e+f)) := by
  have hs : 0 < e+f := by positivity
  field_simp
  ring

theorem solution_rr (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) :
    (0 ≤ p*r ∧ p*r ≤ 1 ↔ p ≤ 1/r) := by
  rw [le_div_iff₀ hr]
  exact and_iff_right (mul_nonneg hp hr.le)

theorem solution_year0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x0 w ↔ (0) ≤ w ∧ w ≤ (51820/7) := by
  unfold best_year0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year0x1 w ↔ (51820/7) ≤ w := by
  unfold best_year0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1x0 w ↔ (0) ≤ w ∧ w ≤ (115380/19) := by
  unfold best_year1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year1x1 w ↔ (115380/19) ≤ w := by
  unfold best_year1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2x0 w ↔ (0) ≤ w ∧ w ≤ (102465/17) := by
  unfold best_year2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year2x1 w ↔ (102465/17) ≤ w := by
  unfold best_year2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_year3x0 w ↔ (0) ≤ w ∧ w ≤ (30073/5) := by
  unfold best_year3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_year3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_year3x1 w ↔ (30073/5) ≤ w := by
  unfold best_year3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_incidence_counter :
    1-(875/10000:ℝ)^Real.exp 0 = 9125/10000 ∧
    1-(1595/10000:ℝ)^Real.exp 0 = 8405/10000 ∧
    1-(875/10000:ℝ)^Real.exp 0 ≠ 875/10000 ∧
    1-(1595/10000:ℝ)^Real.exp 0 ≠ 1595/10000 := by
  norm_num [Real.exp_zero,Real.rpow_one]

theorem solution_reference_repair (s r : ℝ) :
    (1-s^Real.exp 0 = r ↔ s = 1-r) := by
  rw [Real.exp_zero,Real.rpow_one]
  constructor <;> intro h <;> linarith

theorem solution_bounds (s z : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1-s^Real.exp z ∈ Set.Icc (0:ℝ) 1 := by
  have hu := Real.rpow_le_one hs.1 hs.2 (Real.exp_pos z).le
  have hl := Real.rpow_nonneg hs.1 (Real.exp z)
  exact ⟨by linarith,by linarith⟩

/-- If the quoted risk is a population mean, there is exactly one
baseline survival matching that mean, even for heterogeneous scores. -/
theorem solution_calibrate {n : ℕ} [NeZero n] (z : Fin n → ℝ)
    (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃! s : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧
      (∑ i : Fin n, (1-s^Real.exp (z i))) = (n:ℝ)*r := by
  let f : ℝ → ℝ := fun s => ∑ i : Fin n, s^Real.exp (z i)
  have hc : Continuous f := by
    unfold f
    exact continuous_finsetSum _ fun i _ => Real.continuous_rpow_const (Real.exp_pos (z i)).le
  have hzero : f 0 = 0 := by
    unfold f
    apply Finset.sum_eq_zero
    intro i _
    exact Real.zero_rpow (Real.exp_pos _).ne'
  have hone : f 1 = (n:ℝ) := by simp [f]
  have mono : StrictMonoOn f (Set.Icc (0:ℝ) 1) := by
    intro x hx y _ h
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact Real.rpow_lt_rpow hx.1 h (Real.exp_pos (z i))
  have hm : (n:ℝ)*(1-r) ∈ Set.Icc (f 0) (f 1) := by
    rw [hzero,hone]
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hr.2),
      mul_le_of_le_one_right (by positivity) (by linarith [hr.1])⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hm
  have rewriteSum (u : ℝ) : ∑ i : Fin n, (1-u^Real.exp (z i)) = (n:ℝ) - f u := by
    rw [Finset.sum_sub_distrib]
    simp [f]
  refine ⟨s, ⟨hs, ?_⟩, ?_⟩
  · rw [rewriteSum,he]
    ring
  · rintro t ⟨ht,ht'⟩
    apply mono.injOn ht hs
    rw [rewriteSum] at ht'
    linarith

theorem solution_subgroups :
    0 < gain 12741 (29647/100) (31/1000) ∧
    0 < gain 12741 (7591/25) (4/125) ∧
    0 < gain 12741 (3023/10) (31/1000) ∧
    0 < gain 12741 (1503/5) (31/1000) ∧
    0 < gain 12741 (14961/50) (31/1000) ∧
    0 < gain 12741 (14997/50) (31/1000) ∧
    0 < gain 12741 (7642/25) (4/125) ∧
    0 < gain 12741 (7571/25) (3/100) := by norm_num [gain]

theorem solution_average_gap :
    (12741:ℝ) < 1353968/100 ∧ (12741:ℝ) < 1306532/100 ∧
    (1353968:ℝ)/100 < 38223 ∧ (1306532:ℝ)/100 < 38223 := by norm_num

end BioProblems.Proofs.HeartFailureTimeWindows
