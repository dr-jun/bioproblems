import BioProblems.Statements.MyelomaParetoRange

noncomputable section
namespace BioProblems.Proofs.MyelomaParetoRange
open BioProblems.Statements.MyelomaParetoRange

theorem solution_printed {ι : Type} (F : ι → ℝ) (i : ι)
    (h : ∀ j, F j ≤ F i) (m : ℝ) (hm : IsGreatest (Set.range F) m) :
    m - F i = 0 := by
  rcases hm.1 with ⟨j, rfl⟩
  exact sub_eq_zero.mpr (le_antisymm (h j) (hm.2 ⟨i,rfl⟩))
theorem solution_counter : max (1:ℝ) 0 - 1 = 0 ∧ min (1:ℝ) 0 - 1 = -1 := by
  norm_num
theorem solution_corrected (u n x : ℝ) (h : n<u) (hn : n ≤ x) (hu : x ≤ u) :
    0 ≤ loss u n x ∧ loss u n x ≤ 1 := by
  exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
    (div_le_iff_of_neg (by linarith : n-u<0)).mpr (by linarith)⟩
theorem solution_order (u n x y : ℝ) (h : n<u) :
    loss u n x < loss u n y ↔ y < x := by
  unfold loss
  have hx : (x-u)/(n-u) = (u-x)/(u-n) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have hy : (y-u)/(n-u) = (u-y)/(u-n) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hx, hy, div_lt_div_iff_of_pos_right (sub_pos.mpr h)]
  constructor <;> intro hh <;> linarith
theorem solution_support (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a+b+c ≤ 1) :
    3*a+b+c + 2*(3*b+2*(1-a-b-c)) + 2*(3*c+2*(1-a-b-c)) ≤ 8 ∧
    0 ≤ 3*a+b+c ∧ 0 ≤ 1-a-b-c := by constructor <;> [linarith; constructor <;> linarith]

end BioProblems.Proofs.MyelomaParetoRange
