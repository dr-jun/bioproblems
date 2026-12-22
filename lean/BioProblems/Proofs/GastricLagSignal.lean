import BioProblems.Statements.GastricLagSignal

noncomputable section
namespace BioProblems.Proofs.GastricLagSignal
open BioProblems.Statements.GastricLagSignal

theorem solution_fold (x g : ℝ) :
    driftNumerator x g = -(x-1/2)^2*(x-3/4)+(g-3/16)*(1+(28/3)*x^2) := by
  unfold driftNumerator
  ring
theorem solution_exclusion {x g : ℝ} (hx : x < 3/4) (hg : 3/16 < g) :
    0 < driftNumerator x g := by
  rw [solution_fold]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (by linarith))
    (mul_pos (by linarith) (by positivity))
theorem solution_symmetric (a : ℝ) : cross a a = 0 := by simp [cross]
theorem solution_rotation (a b t : ℝ) : cross (a+b*t) (a-b*t) = 4*b^2*t^2 := by
  unfold cross
  ring
theorem solution_lead : (0.7775:ℝ)-0.5775 = 1/5 ∧ (0.5775:ℝ)>0.2 := by norm_num

end BioProblems.Proofs.GastricLagSignal
