import BioProblems.Statements.ContactGrowthFiveLimits

noncomputable section
namespace BioProblems.Proofs.ContactGrowthFiveLimits
open BioProblems.Statements.ContactGrowthFiveLimits

theorem solution_surface (n b d s q : ℝ) (hn : 0 < n) (hb : 0 < b) :
    drift n b d q = b*s - d*n ↔ q = block n s := by
  unfold drift block
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  constructor
  · intro h
    have e : n*(1-q) = s := by
      apply mul_left_cancel₀ hb.ne'
      linarith
    field_simp
    linarith
  · intro h
    field_simp at h
    linear_combination -b*h

theorem solution_fractal_conflict :
    drift 256 1 0 (1 - 2/16) = 32 ∧
    drift 256 1 0 (block 256 64) = 64 ∧
    drift 256 1 0 (1-1/256) = 1 ∧
    drift 256 1 0 ((1-1/16)^2) = 31 := by norm_num [drift,block]

theorem solution_radial_error (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    2*x - (1-(1-x)^2) = x^2 ∧
    3*x - (1-(1-x)^3) = x^2*(3-x) ∧
    0 ≤ x^2*(3-x) ∧ x^2*(3-x) ≤ 3*x^2 := by
  exact ⟨by ring, by ring, mul_nonneg (sq_nonneg _) (by linarith),
    by nlinarith [mul_nonneg (sq_nonneg x) hx]⟩

theorem solution_no_space (n b d : ℝ) :
    drift n b d 0 = (b-d)*n ∧ drift n b d 1 = -d*n := by
  unfold drift
  constructor <;> ring

theorem solution_gompertz_remainder (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x - (1-Real.exp (-x)) ∧ x-(1-Real.exp (-x)) ≤ x^2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · have h : (x+1) * Real.exp (-x) ≤ 1 := by
      calc
        _ ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel,Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) hx]

end BioProblems.Proofs.ContactGrowthFiveLimits
