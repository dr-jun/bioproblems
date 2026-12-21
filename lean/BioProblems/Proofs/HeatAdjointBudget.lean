import BioProblems.Statements.HeatAdjointBudget
open BioProblems.Statements.HeatAdjointBudget

namespace BioProblems.Proofs.HeatAdjointBudget

/- eq:system, boundary_cond, thm:wellposedness, thm:existence_opt_control, thm:diff_solution_op, first-order conditions
   https://arxiv.org/src/2604.24108 -/

theorem solution_terminal (x y z p q l t A B : ℝ)
    (hz : z=A) (hp : p+t*q=B-l*A) :
    z*(x+l*y)+p*y+t*q*y = A*x+B*y := by
  rw [hz]
  linear_combination y*hp

theorem solution_project (a b z c u : ℝ) (hc : 0 < c) (hu : u ∈ Set.Icc a b)
    (vi : heatVI a b z c u) :
    u = max a (min b (-z/c)) := by
  obtain ⟨hl,hr⟩ := hu
  rcases le_total (-z/c) a with h|h
  · rw [min_eq_right (h.trans (hl.trans hr)), max_eq_left h]
    by_contra ne
    have hs := lt_of_le_of_ne hl (Ne.symm ne)
    have hz := (div_le_iff₀ hc).mp h
    exact (not_lt.mpr (vi a ⟨le_rfl,hl.trans hr⟩))
      (mul_neg_of_pos_of_neg (by nlinarith) (by linarith))
  rcases le_total b (-z/c) with j|j
  · rw [min_eq_left j, max_eq_right (hl.trans hr)]
    by_contra ne
    have hs := lt_of_le_of_ne hr ne
    have hz := (le_div_iff₀ hc).mp j
    exact (not_lt.mpr (vi b ⟨hl.trans hr,le_rfl⟩))
      (mul_neg_of_neg_of_pos (by nlinarith) (by linarith))
  · rw [min_eq_right j, max_eq_right h]
    have v := vi (-z/c) ⟨h,j⟩
    have eq : z+c*u = -(c*((-z/c)-u)) := by field_simp; ring
    rw [eq] at v
    by_contra ne
    nlinarith [mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne)))]

end BioProblems.Proofs.HeatAdjointBudget
