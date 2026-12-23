import BioProblems.Statements.ThaiRenalProgression
open BioProblems.Statements.ThaiRenalProgression

namespace BioProblems.Proofs.ThaiRenalProgression

/- PMC11696104 · Transition probabilities, ICER equation and Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11696104/ -/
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

theorem solution_lifetime_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_lifetime0 w ↔ (0) ≤ w ∧ w ≤ (2351550/19) := by
  unfold best_lifetime0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_lifetime_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_lifetime1 w ↔ False := by
  unfold best_lifetime1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_lifetime_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_lifetime2 w ↔ (2351550/19) ≤ w ∧ w ≤ (740800) := by
  unfold best_lifetime2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_lifetime_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_lifetime3 w ↔ (740800) ≤ w := by
  unfold best_lifetime3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_polynomial_first_drop (n : ℕ) :
    (0 ≤ -21*(n:ℤ)^2+239*n+1833 ↔ n ≤ 16) := by
  constructor
  · intro h
    by_contra! hl
    have hn : 17 ≤ (n:ℤ) := by omega
    nlinarith [sq_nonneg ((n:ℤ)-17)]
  · intro hl
    have hn : (n:ℤ) ≤ 16 := by omega
    have h0 : 0 ≤ (n:ℤ) := by omega
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hn)]

theorem solution_delta (t : ℝ) :
    (-7*(t+1)^3+130*(t+1)^2+1710*(t+1)+460) -
    (-7*t^3+130*t^2+1710*t+460) = -21*t^2+239*t+1833 := by ring

theorem solution_range (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 27) :
    0 < -7*t^3+130*t^2+1710*t+460 ∧ -7*t^3+130*t^2+1710*t+460 < 100000 := by
  constructor
  · have eq : -7*t^3+130*t^2+1710*t+460 =
        460 + t*(117 + (27-t)*(7*t+59)) := by ring
    rw [eq]
    have : 0 ≤ 27-t := by linarith
    positivity
  · have h1 : 0 ≤ t*(t-10)^2 := by positivity
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]

theorem solution_negative_tail (t : ℝ) (ht : 28 ≤ t) :
    -7*t^3+130*t^2+1710*t+460 ≤ -3404 := by
  have hn : 0 ≤ t-28 := by linarith
  nlinarith [sq_nonneg (t-28),show 0 ≤ (t-28)^3 by positivity]

theorem solution_clip (p : ℝ) :
    0 ≤ max 0 (min 1 p) ∧ max 0 (min 1 p) ≤ 1 ∧
    (max 0 (min 1 p) = p ↔ 0 ≤ p ∧ p ≤ 1) := by
  have h := le_max_left (0:ℝ) (min 1 p)
  have hu : max 0 (min 1 p) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine ⟨h,hu,?_⟩
  constructor
  · intro he
    rw [he] at h hu
    exact ⟨h,hu⟩
  · rintro ⟨hl,hh⟩
    rw [min_eq_right hh,max_eq_right hl]

theorem solution_ly_inconsistent :
    (158309:ℝ) * (42/100) ≠ 70207 ∧ (117296:ℝ) * (48/100) ≠ 47031 ∧
    (136685:ℝ) * (52/100) ≠ 69254 ∧
    (70207:ℝ)/(42/100) = 3510350/21 ∧ (47031:ℝ)/(48/100) = 391925/4 ∧
    (69254:ℝ)/(52/100) = 1731350/13 := by norm_num

theorem solution_drug_components :
    (61586:ℝ)+261987+98899+148276+91326-600489 = 61585 ∧
    (71335:ℝ)+282717+86839+129056+78702-577313 = 71336 ∧
    (75405:ℝ)+284467+93391+137596+84082-599537 = 75404 := by norm_num

theorem solution_cost_convention :
    0 < gain 160000 47031 (38/100) ∧
    gain 160000 (47031+71335) (38/100) < 0 ∧
    gain 160000 (70207+61586) (33/100) < 0 ∧
    gain 160000 (69255+75405) (41/100) < 0 := by norm_num [gain]

theorem solution_invalid (t : ℝ) (ht : 28 ≤ t) :
    -7*t^3+130*t^2+1710*t+460 < 0 := by
  have h : 0 ≤ t - 28 := by linarith
  nlinarith [sq_nonneg (t-28),pow_nonneg h 3]

theorem solution_yearTotal_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearTotal0 w ↔ (0) ≤ w ∧ w ≤ (391925/4) := by
  unfold best_yearTotal0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearTotal_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearTotal1 w ↔ False := by
  unfold best_yearTotal1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearTotal_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearTotal2 w ↔ (391925/4) ≤ w ∧ w ≤ (555600) := by
  unfold best_yearTotal2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearTotal_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearTotal3 w ↔ (555600) ≤ w := by
  unfold best_yearTotal3 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

end BioProblems.Proofs.ThaiRenalProgression
