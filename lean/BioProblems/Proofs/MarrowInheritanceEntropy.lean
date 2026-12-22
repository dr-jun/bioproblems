import BioProblems.Statements.MarrowInheritanceEntropy

noncomputable section
namespace BioProblems.Proofs.MarrowInheritanceEntropy
open BioProblems.Statements.MarrowInheritanceEntropy

theorem solution_transition (p q : ℝ) :
    (1-q+p=1 ↔ p=q) ∧ 1-q+q=1 ∧ 1-p+p*(1-q)+p*q=1 := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> intro h <;> linarith
  · ring
  · ring
theorem solution_counter : (1:ℝ)-1/2+1/4=3/4 ∧ (1:ℝ)-1/2+1/2=1 := by norm_num
theorem solution_grouping (w a b : ℝ) :
    grouped w a b * grouped w (1-a) (1-b) - splitPair w a b ^2 =
    w*(1-w)*(a-b)^2 := by unfold grouped splitPair; ring
theorem solution_bias (w a b : ℝ) (hw : 0 < w) (hu : w<1) (h : a ≠ b) :
    splitPair w a b ^2 < grouped w a b * grouped w (1-a) (1-b) := by
  have h1 := mul_pos (mul_pos hw (sub_pos.mpr hu)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  linarith [solution_grouping w a b]
theorem solution_conditional (x y : ℝ) (h : y<x) (hp : 0 ≤ y) :
    1/3 < 2*x/(2*x+4*y) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith
theorem solution_survival (s : ℝ) (hs : 0 < s) (hu : s<1) : s < 1-(1-s)^2 := by
  nlinarith [mul_pos hs (sub_pos.mpr hu)]
theorem solution_gw (q x : ℝ) :
    q+(1-q)*x^2-x=(x-1)*((1-q)*x-q) := by ring

end BioProblems.Proofs.MarrowInheritanceEntropy
