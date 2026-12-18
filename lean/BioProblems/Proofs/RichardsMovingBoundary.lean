import BioProblems.Statements.RichardsMovingBoundary

open BioProblems.Statements.RichardsMovingBoundary

/- 2506.05992 · Model 2, daily development function and supplement §1.3.
   Machine-checked component of TrackBEight §6. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.RichardsMovingBoundary
noncomputable section

theorem solution_step (x g loss : ℝ) (hx : 0 < x) :
    (update x g loss > x ↔ g > loss) ∧ (update x g loss = x ↔ g = loss) := by
  unfold update
  rcases le_total 0 (x+g-loss) with h|h
  · rw [max_eq_right h]
    constructor <;> constructor <;> intro <;> linarith
  · rw [max_eq_left h]
    constructor <;> constructor <;> intro <;> linarith

theorem solution_peak (x : ℝ) : G x ≤ 1/4 := by
  unfold G
  nlinarith [sq_nonneg (x-1/2)]

theorem solution_loss_crossing (a b x : ℝ) (h : a < x) (k : x < b)
    (hb : b ≤ 1/2) : G a < G x ∧ G x < G b := by
  unfold G
  constructor <;> nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1-a-x by linarith),
    mul_pos (sub_pos.mpr k) (show 0 < 1-x-b by linarith)]

theorem solution_switch :
    update (1/4) (G (1/4)) (1/8) = 5/16 ∧
    update (5/16) (G (5/16)) (15/64) < 5/16 ∧ 15/64 < (1/4:ℝ) := by
  norm_num [update,G]

theorem solution_scaling (a v : ℝ) (ha : 0 < a) :
    a*v / a = v ∧ a*v / (1/a) = a^2*v := by
  constructor
  · exact mul_div_cancel_left₀ v ha.ne'
  · rw [one_div, div_inv_eq_mul]
    ring

theorem solution_scaling_counter : (2:ℝ)*3 / (1/2) ≠ 3 := by norm_num

theorem solution_separation (lo hi g h rate : ℝ) (hr : 0 < rate)
    (hd : hi > lo) (hm : rate*(hi-lo) ≤ h-g) : g < h := by nlinarith

end
end BioProblems.Proofs.RichardsMovingBoundary
