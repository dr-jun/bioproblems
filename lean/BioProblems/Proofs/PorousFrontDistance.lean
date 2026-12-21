import BioProblems.Statements.PorousFrontDistance
open BioProblems.Statements.PorousFrontDistance

namespace BioProblems.Proofs.PorousFrontDistance

/- main, main2, 1.1, L.5.3, T.main_weaker_assumption, C.6.2_weaker_assumption, T.main, 6.112
   https://arxiv.org/src/2403.05804 -/

theorem solution_exponent : correctPower (1/2) 5 = 1/512 ∧
    correctPower (1/2) 5 ≠ 1/2 := by norm_num [correctPower]

theorem solution_mean (a b h : ℝ) (hh : 0 < h) (he : a = h*b) :
    a/h = b := by rw [he, mul_div_cancel_left₀ _ hh.ne']

theorem solution_repair (z : ℝ) (hz : 0 < z) (n : ℕ) : 0 < correctPower z n := by
  unfold correctPower
  positivity

theorem solution_transfer (R D C B w : ℝ) (hw : 0 < w)
    (h : w*R ≤ D + w*B) (hd : D ≤ w*C) :
    R ≤ B+C := by
  apply le_of_mul_le_mul_left _ hw
  linarith

theorem solution_shift (x t y C r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : |x-y| ≤ C*r) : nearby x t y (t-r^2) ((C+1)*r) := by
  unfold nearby
  rw [show t-(t-r^2) = r^2 by ring, abs_of_nonneg (sq_nonneg r)]
  nlinarith

theorem solution_empty_ball (x y z R r : ℝ) (h : |x-z| ≤ r)
    (h1 : |y-z| ≥ R) : R-r ≤ |x-y| := by
  have hh := abs_add_le (y-x) (x-z)
  rw [sub_add_sub_cancel, abs_sub_comm y x] at hh
  linarith

theorem solution_average_order :
    ¬ ((4:ℝ)/8 ≥ (2:ℝ)*1/2) ∧ 4/8 ≥ (1:ℝ)/2 := by norm_num

theorem solution_nested (small large : ℝ) (h : small ≤ large) :
    small/2 ≤ 4*(large/8) := by linarith

theorem solution_wrong_nesting : ¬ ((0:ℝ)/2 ≥ 1/8) := by norm_num

end BioProblems.Proofs.PorousFrontDistance
