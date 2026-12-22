import BioProblems.Statements.EpithelialStressSwitch

noncomputable section
namespace BioProblems.Proofs.EpithelialStressSwitch
open BioProblems.Statements.EpithelialStressSwitch

theorem solution_complement (x : ℝ) : sigmoid (-x)=1-sigmoid x := by
  unfold sigmoid
  rw [neg_sq,neg_div]
  ring
theorem solution_matching (x s : ℝ) : growth x s + death x s = 1 := by
  unfold growth death
  ring
theorem solution_excess (x y s t : ℝ) :
    1 < growth x s + death y t ↔ t*sigmoid y < s*sigmoid x := by
  unfold growth death
  constructor <;> intro h <;> linarith
theorem solution_anoikis (x a b : ℝ) (h : a < b) (hx : 0 < sigmoid x) :
    death x b < death x a := by
  unfold death
  linarith [mul_lt_mul_of_pos_right h hx]
theorem solution_symmetric (x : ℝ) :
    (sigmoid x+sigmoid (-x))/2 = 1/2 := by rw [solution_complement]; ring

end BioProblems.Proofs.EpithelialStressSwitch
