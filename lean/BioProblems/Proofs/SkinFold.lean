import BioProblems.Statements.SkinFold
open BioProblems.Statements.SkinFold

namespace BioProblems.Proofs.SkinFold

/- Methods Model description e177, Table 1, Figs 4–5, S3 · https://doi.org/10.1371/journal.pone.0019895 -/
theorem solution_fold (a b c d x : ℝ) (h : cubic a b c d x = 0)
    (g : 3*a*x^2+2*b*x+c=0) :
    disc a b c d = 0 ∧ ∀ y, cubic a b c d y = (y-x)^2*(a*y+b+2*a*x) := by
  unfold cubic at h
  have hc : c = -3*a*x^2-2*b*x := by linarith
  have hd : d = 2*a*x^3+b*x^2 := by linear_combination h - x*g
  rw [hc,hd]
  constructor
  · unfold disc
    ring
  · intro y
    unfold cubic
    ring

theorem solution_double_root (a b c d x : ℝ) (h : cubic a b c d x = 0)
    (g : 3*a*x^2+2*b*x+c=0) :
    2*(b^2-3*a*c)*x=9*a*d-b*c := by
  unfold cubic at h
  linear_combination -9*a*h + (3*a*x+b)*g

theorem solution_minimum (a b c d x : ℝ) (ha : 0<a) (hd : 0<d)
    (_hx : 0<x) (h : cubic a b c d x = 0) (g : 3*a*x^2+2*b*x+c=0) :
    ∀ y : ℝ, 0 ≤ y → y ≠ x → 0 < cubic a b c d y := by
  intro y hy hne
  have e := (solution_fold a b c d x h g).2 0
  simp [cubic] at e
  have h₁ : 0 < b+2*a*x := by
    by_contra! hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hc]
  rw [(solution_fold a b c d x h g).2 y]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by nlinarith)

end BioProblems.Proofs.SkinFold
