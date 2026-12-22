import BioProblems.Statements.SkinInsertionBarrier

noncomputable section
namespace BioProblems.Proofs.SkinInsertionBarrier
open BioProblems.Statements.SkinInsertionBarrier

theorem solution_weight {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a < b) :
    barrier t b < barrier t a :=
  mul_lt_mul_of_neg_left (Real.log_lt_log ha hab) (by linarith : -t < 0)

theorem solution_translation {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (r : ℝ) :
    barrier t (w*Real.exp (-r/t)) = barrier t w + r := by
  unfold barrier
  rw [Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

theorem solution_heterogeneity {x : ℝ} (h : 0 < x) :
    barrier 1 ((Real.exp x+Real.exp (-x))/2) < barrier 1 1 := by
  apply solution_weight (by norm_num) (by norm_num)
  rw [Real.exp_neg]
  have hp := Real.exp_pos x
  have hs : 0 < (Real.exp x-1)^2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))
  field_simp
  nlinarith

theorem solution_range {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    -1/2 ≤ order x ∧ order x ≤ 1 := by
  unfold order
  constructor <;> nlinarith [sq_nonneg x]

theorem solution_doubling (t a n v : ℝ) : modulus t a n (2*v) = modulus t a n v/4 := by
  unfold modulus
  ring

end BioProblems.Proofs.SkinInsertionBarrier
