import BioProblems.Statements.PharmacistPressureCost
open BioProblems.Statements.PharmacistPressureCost

namespace BioProblems.Proofs.PharmacistPressureCost

/- PMC10625044 · Model and cost-effectiveness outcomes, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10625044/ -/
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

theorem solution_discounted_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_discounted0 w ↔ False := by
  unfold best_discounted0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_discounted_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_discounted1 w ↔ (0) ≤ w := by
  unfold best_discounted1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_gross_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_gross0 w ↔ False := by
  unfold best_gross0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_gross_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_gross1 w ↔ (0) ≤ w := by
  unfold best_gross1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_rollout (future : ℝ) :
    ((92100000/2)*10162+future=1137000000000 ↔ future=669039900000) := by
  constructor <;> intro h <;> linarith

theorem solution_initial_insufficient :
    (92100000:ℝ)/2*10162 < 1137000000000 ∧
    (92100000:ℝ)/2*13625 < 1137000000000 := by norm_num

theorem solution_cohorts (n : ℕ) (pop cost : Fin n → ℝ) (α : ℝ) :
    ∑ j, (α*pop j)*cost j = α * ∑ j, pop j*cost j := by
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem solution_direct_costs (w additional : ℝ) :
    (0 ≤ gain w (-10162+additional) (62/100) ↔ additional ≤ 10162+62*w/100) := by
  unfold gain
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.PharmacistPressureCost
