import BioProblems.Statements.CollagenLocalLoad

noncomputable section
namespace BioProblems.Proofs.CollagenLocalLoad
open BioProblems.Statements.CollagenLocalLoad

theorem solution_square {a b : ℝ} (h : 0 < a+b) (d x : ℝ) :
    stored a b d x = stiffness a b*d^2/2+(a+b)*(x-share a b d)^2/2 := by
  unfold stored stiffness share
  field_simp
  ring

theorem solution_minimum {a b : ℝ} (h : 0 < a+b) (d x : ℝ) :
    stored a b d (share a b d) ≤ stored a b d x ∧
    (stored a b d (share a b d) = stored a b d x ↔ x = share a b d) := by
  rw [solution_square h,solution_square h d x,sub_self]
  constructor
  · nlinarith [mul_nonneg h.le (sq_nonneg (x-share a b d))]
  · constructor
    · intro he
      by_contra hh
      nlinarith [mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))]
    · intro he
      rw [he,sub_self]

theorem solution_balance {a b : ℝ} (h : 0 < a+b) (d : ℝ) :
    a*share a b d = b*(d-share a b d) := by
  unfold share
  field_simp
  ring

theorem solution_stiffness_ambiguity :
    stiffness 2 2 = stiffness 3 (3/2) ∧ share 2 2 1 ≠ share 3 (3/2) 1 := by
  norm_num [stiffness,share]

theorem solution_disconnected (d x : ℝ) : stored 0 0 d x = 0 := by simp [stored]

end BioProblems.Proofs.CollagenLocalLoad
