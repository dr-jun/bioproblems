import BioProblems.Statements.ProstateMatchedScores

noncomputable section
namespace BioProblems.Proofs.ProstateMatchedScores
open BioProblems.Statements.ProstateMatchedScores

theorem solution_scale {r : ℝ} (h : 0 < r) (a b : ℝ) :
    score (r*a) (b/r) = score a b := by unfold score; field_simp

theorem solution_reconstruct {b c u v : ℝ} (h : b ≠ 0)
    (he : score 1 b = score 1 c) (hs : score u b = score v c) :
    b=c ∧ u=v := by
  simp [score] at he
  subst c
  exact ⟨rfl,mul_right_cancel₀ h hs⟩

theorem solution_null : score (1/4) 0 = score (3/4) 0 ∧ (1:ℝ)/4 ≠ 3/4 := by
  norm_num [score]

theorem solution_one_case {r : ℝ} (h : 0 < r) (x y : ℝ) :
    paired (r*x) (r*y) = paired x y := by
  unfold paired
  rw [← mul_add,mul_div_mul_left _ _ h.ne']

theorem solution_ambiguity {x y w : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    totalTwo x y w < paired x y := by
  unfold totalTwo paired
  exact div_lt_div_of_pos_left hx (by positivity) (by linarith)

theorem solution_printed_sum : totalTwo 1 1 1 = 1/3 ∧ paired 1 1 = 1/2 ∧
    totalTwo 1 1 1 ≠ paired 1 1 := by norm_num [totalTwo,paired]

end BioProblems.Proofs.ProstateMatchedScores
