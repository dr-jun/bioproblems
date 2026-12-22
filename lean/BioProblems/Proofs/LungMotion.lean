import BioProblems.Statements.LungMotion

namespace BioProblems.Proofs.LungMotion
open BioProblems.Statements.LungMotion

theorem solution_compare (a b x : ℝ) : sqMargin a b x ≤ (a+b)^2 ↔ x^2 ≤ 2*a*b := by
  unfold sqMargin
  constructor <;> intro h <;> linarith

theorem solution_excursion (a b x t : ℝ) :
    x^2 ≤ sqMargin a b (t*x) ↔ (1-t^2)*x^2 ≤ a^2+b^2 := by
  unfold sqMargin
  constructor <;> intro h <;> linarith

theorem solution_partition (n n₁ n₂ m₁ m₂ : ℕ)
    (h : n = n₁+n₂) (g : n=m₁+m₂) : n₁+n₂=m₁+m₂ := h.symm.trans g

theorem solution_incompatibility :
    ¬ ∃ x y z : ℕ, (x=4+3 ∧ x=1+8) ∨ (y=2+3 ∧ y=1+2) ∨ (z=2+3 ∧ z=2+7) := by
  omega

theorem solution_no_rounded_mean (m x y : ℝ) (hm : 7.45 ≤ m)
    (hx : x ≤ 5.55) (hy : y ≤ 7.15) : 18*x+43*y < 61*m := by linarith

theorem solution_tail_bound (n k t q : ℝ) (hk : 0 < k) (hn : k < n)
    (h : t^2/k+t^2/(n-k) ≤ q) : n*t^2 ≤ q*k*(n-k) := by
  have := sub_pos.mpr hn
  field_simp at h
  linarith

theorem solution_lateral_impossible (s t : ℝ)
    (ht : 5*(10-3.65) ≤ t) (hs : s ≤ 60*1.75^2) :
    ¬ (61*t^2 ≤ s*5*(61-5)) := by nlinarith

end BioProblems.Proofs.LungMotion
