import BioProblems.Statements.CoMedication

namespace BioProblems.Proofs.CoMedication
open BioProblems.Statements.CoMedication

theorem solution_ratio (d c : ℝ) (hd : 0 < d) (hc : 0 < c) :
    (d/(c*(1-0.289)))/(d/c) = 1000/711 := by field_simp; norm_num

theorem solution_split (x : ℝ) (hx : 1 < x) :
    kernel x/2 - kernel (x^2) = 1/(2*(1+x)) := by
  have h : 0 < x-1 := by linarith
  have g : 0 < x^2-1 := by nlinarith
  have i : 0 < 1+x := by linarith
  unfold kernel
  field_simp
  ring

theorem solution_split_gain (x y a b : ℝ) (hx : 1 < x) (hy : 1 < y)
    (hab : a ≠ b) (hor : a < b ↔ x < y) (hrev : b < a ↔ y < x) :
    0 < ((kernel x/2 - kernel (x^2))-(kernel y/2 - kernel (y^2)))/(b-a) := by
  rw [solution_split x hx,solution_split y hy]
  rcases lt_or_gt_of_ne hab with h|h
  · have := hor.mp h
    exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))) (sub_pos.mpr h)
  · have := hrev.mp h
    exact div_pos_of_neg_of_neg (sub_neg.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))) (sub_neg.mpr h)

theorem solution_laws (w : ℝ) :
    (-w+w)/2 = (-2*w+2*w)/8 ∧ ((-w)^2+w^2)/2 = ((-2*w)^2+(2*w)^2)/8 := by
  constructor <;> ring

theorem solution_probability (u v : ℕ) (hv : v ≤ 2) : 4*u = 6+v ↔ u=2 ∧ v=2 := by omega

end BioProblems.Proofs.CoMedication
