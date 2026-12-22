import BioProblems.Statements.BlastocystLandscapeFold
open BioProblems.Statements.BlastocystLandscapeFold

namespace BioProblems.Proofs.BlastocystLandscapeFold

/- PMC11112346 · Eqs. 2–5, Fig. 2 and Figs. 3–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11112346/ -/
theorem solution_branches (x y u w k c : ℝ) :
    (4*x^3 + 2*c*x*y = 0 ∧ axisY y u w k+c*x^2=0) ↔
    (x=0 ∧ axisY y u w k=0) ∨ (x^2 = -c*y/2 ∧ offY y u w k c=0) := by
  unfold offY
  have eq : 4*x^3+2*c*x*y = 2*x*(2*x^2+c*y) := by ring
  rw [eq]
  constructor
  · rintro ⟨h,g⟩
    rcases mul_eq_zero.mp h with hx|hz
    · have hx' : x=0 := by linarith
      subst x
      exact Or.inl ⟨rfl, by simpa using g⟩
    · right
      exact ⟨by linarith,by nlinarith [congrArg (fun t => c*t) hz]⟩
  · rintro (⟨rfl,h⟩|⟨h,g⟩)
    · simp [h]
    · rw [h]
      constructor
      · ring
      · linarith

theorem solution_hessian (x y u c : ℝ) (h : x^2 = -c*y/2) :
    detH x y u c = -4*c*y*(12*y^2-6*y+2*u-c^2/2) := by
  unfold detH
  rw [mul_pow,h]
  ring

theorem solution_double (a y : ℝ) (h : 12*a^2-6*a-2=0) :
    axisY y (-1) 1 (-4*a^3+3*a^2+2*a) = (y-a)^2*(4*y+8*a-3) := by
  unfold axisY
  linear_combination (y-a)*h

theorem solution_fold (a y k : ℝ) (ha : 3 < 8*a) (hy : 0 ≤ y)
    (h : 12*a^2-6*a-2=0) (hk : -4*a^3+3*a^2+2*a < k) :
    0 < axisY y (-1) 1 k := by
  have hm : 0 ≤ (y-a)^2*(4*y+8*a-3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  rw [← solution_double a y h] at hm
  unfold axisY at *
  linarith

theorem solution_dual_monotone (y : ℝ) : 0 < 12*y^2-6*y+2 := by
  nlinarith [sq_nonneg (4*y-1)]

theorem solution_connection (y a b c : ℝ) (ha : a < y) (hb : y < b) (hc : b < c) :
    -4*(y-a)*(y-b)*(y-c) < 0 := by
  have p : 0 < 4*(y-a)*(b-y)*(c-y) := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
  linarith

end BioProblems.Proofs.BlastocystLandscapeFold
