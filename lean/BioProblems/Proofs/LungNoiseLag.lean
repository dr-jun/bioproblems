import BioProblems.Statements.LungNoiseLag

noncomputable section
namespace BioProblems.Proofs.LungNoiseLag
open BioProblems.Statements.LungNoiseLag

theorem solution_index {k : ℝ} (hk : 1 ≤ k) : whiteLag k = 0 := by
  unfold whiteLag
  rw [abs_of_nonneg (by linarith : 0 ≤ k+1),abs_of_nonneg (by linarith : 0 ≤ k),
    abs_of_nonneg (by linarith : 0 ≤ k-1)]
  ring

theorem solution_even (k : ℝ) : whiteLag (-k) = whiteLag k := by
  unfold whiteLag
  rw [show -k+1=-(k-1) by ring,show -k-1=-(k+1) by ring,abs_neg,abs_neg,abs_neg]
  ring

theorem solution_shift_counter : whiteLag 1 ≠ 1 ∧ whiteLag (1-1) = 1 := by
  norm_num [whiteLag]

theorem solution_quadratic {r : ℝ} (hl : -1 ≤ r) (hu : r ≤ 1) (x y : ℝ) :
    0 ≤ pairVar r x y := by
  have h : 0 ≤ 1-r^2 := by nlinarith
  have e : pairVar r x y = (x+r*y)^2+(1-r^2)*y^2 := by unfold pairVar; ring
  rw [e]
  positivity

theorem solution_correct_bayes {p a b : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    post p a b/(1-post p a b) = (p/(1-p))*(a/b) := by
  have hd : 0 < 1-p := by linarith
  have hf : 1-post p a b = (1-p)*b/(p*a+(1-p)*b) := by
    unfold post
    field_simp
    ring
  rw [hf]
  unfold post
  field_simp

theorem solution_posterior_not_prior :
    post (1/4) (2/3) (1/3) = 2/5 ∧ post (2/5) (2/3) (1/3) ≠ 2/5 := by norm_num [post]

end BioProblems.Proofs.LungNoiseLag
