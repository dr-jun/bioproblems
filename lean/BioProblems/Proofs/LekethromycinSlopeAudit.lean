import BioProblems.Statements.LekethromycinSlopeAudit
open BioProblems.Statements.LekethromycinSlopeAudit

namespace BioProblems.Proofs.LekethromycinSlopeAudit

/- PMC9494998 · §4.6 Eqs 2–6, Tables 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9494998/ -/
theorem solution_residuals (p q : ℝ) :
    (1-(p-q))^2 + (-2-p)^2 + (1-(p+q))^2 = 6 + 3*p^2 + 2*q^2 := by ring

theorem solution_eq4_counter :
    ((1-0)+(-2-0)+(1-0) : ℝ)*(1^2+(-2)^2+1^2) = 0 ∧
    ∀ p q : ℝ, 6 ≤ (1-(p-q))^2 + (-2-p)^2 + (1-(p+q))^2 := by
  refine ⟨by norm_num,fun p q => ?_⟩
  rw [solution_residuals]; nlinarith [sq_nonneg p,sq_nonneg q]

theorem solution_eq5_counter : (Real.sqrt 6 / 2)^2 ≠ (3 : ℝ) ∧
    (Real.sqrt 6 / Real.sqrt 2)^2 = (3 : ℝ) := by
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num

theorem solution_corrected (res xx n : ℝ) (hr : 0 ≤ res) (hx : 0 < xx) (hn : 2 < n) :
    (Real.sqrt (res/(n-2))/Real.sqrt xx)^2 = res/((n-2)*xx) := by
  have h := sub_pos.mpr hn
  rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hx.le]
  field_simp

theorem solution_eq6_counter (b r : ℝ) (hr : 0 < r) :
    ¬ contains (b-r) (b-r) b ∧ contains (b-r) (b+r) b := by
  unfold contains; constructor
  · rintro ⟨_,h⟩; linarith
  · constructor <;> linarith

theorem solution_equivalence (b r lo hi : ℝ) (hr : 0 ≤ r) :
    (∀ x, contains (b-r) (b+r) x → lo < x ∧ x < hi) ↔
    lo+r < b ∧ b < hi-r := by
  constructor
  · intro h
    have a := h (b-r) ⟨le_rfl,by linarith⟩
    have c := h (b+r) ⟨by linarith,le_rfl⟩
    constructor <;> linarith
  · rintro ⟨h,k⟩ x ⟨a,c⟩; constructor <;> linarith

theorem solution_table6 :
    (∀ x : ℝ, contains 0.05 1.04 x → x ≠ 7.46) ∧
    (0.69 + 1.68 : ℝ)/2 ≠ 1.2833 ∧ (0.05 + 1.04 : ℝ)/2 = 0.545 ∧
    (0.69 + 1.68 : ℝ)/2 = 1.185 ∧ (2 : ℝ) < 2.2 := by
  refine ⟨fun x h => ?_,by norm_num⟩
  linarith [h.2]

theorem solution_slope_variance (res n xx : ℝ) (hx : 0 < xx) :
    res*xx/xx^2/(n-2) = res/((n-2)*xx) := by
  by_cases h : n-2 = 0
  · simp [h]
  · field_simp

theorem solution_table5 :
    min 2.20 (min 2.00 (3.00 : ℝ)) = 2 ∧
    max 2.20 (max 2.00 (3.00 : ℝ)) = 3 := by norm_num [min_def,max_def]

end BioProblems.Proofs.LekethromycinSlopeAudit
