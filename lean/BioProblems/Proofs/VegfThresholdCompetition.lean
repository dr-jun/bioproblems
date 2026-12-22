import BioProblems.Statements.VegfThresholdCompetition
open BioProblems.Statements.VegfThresholdCompetition

namespace BioProblems.Proofs.VegfThresholdCompetition

/- arXiv:1606.07269 · Models 1, 2, 3.1, 3.2, reaction matrices, kinetic rate tables and Results · https://arxiv.org/abs/1606.07269 -/
theorem solution_ratio (n : ℕ) (l : ℝ) (h : (n:ℝ)≤l) (p : 0<l) : series n l = (l-n)/l := by
  induction n generalizing l with
  | zero =>
    simp [series,p.ne']
  | succ n ih =>
    push_cast at h
    rw [series]
    by_cases z : l=1
    · have hn : (n:ℝ)=0 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      simp [z,hn]
    have h₁ : 0<l-1 := by
      have hg : 1≤l := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      exact sub_pos.mpr (lt_of_le_of_ne hg (Ne.symm z))
    rw [ih (l-1) (by linarith) h₁]
    push_cast
    field_simp
    ring
theorem solution_loss (a l j d m w : ℝ) (hl : 0<l) :
    w*(a*l*((l-j)/l-1)-d*m) = -w*(a*j+d*m) := by field_simp; ring
theorem solution_strict (a n w d m : ℝ) (ha : 0 < a) (hn : 0 < n) (hw : 0 < w)
    (hd : 0 ≤ d) (hm : 0 ≤ m) : -w*(a*n+d*m)<0 := by
  rw [neg_mul]
  exact neg_lt_zero.mpr (mul_pos hw (add_pos_of_pos_of_nonneg (mul_pos ha hn) (mul_nonneg hd hm)))
theorem solution_first (a b c d l : ℝ) :
    b*(a*(1-1/l)*c-a*c)-a*d*c = -a*c*(b/l+d) := by ring
theorem solution_delayed (a b c d l g : ℝ) :
    g*(b*(a*(1-1/l)*c-a*c)-a*d*c) = -a*c*g*(b/l+d) := by ring
theorem solution_all_paths {α : Type} (s : Finset α) (h : s.Nonempty) (f : α → ℝ)
    (hf : ∀ i ∈ s, f i < 0) : ∑ i ∈ s, f i < 0 := Finset.sum_neg hf h

end BioProblems.Proofs.VegfThresholdCompetition
