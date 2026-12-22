import BioProblems.Statements.CrcSharedImmuneMixture

noncomputable section
namespace BioProblems.Proofs.CrcSharedImmuneMixture
open BioProblems.Statements.CrcSharedImmuneMixture

theorem solution_common_cancels (e c u v : ℝ) :
    mixture e c u-mixture e c v=(1-e)*(u-v) := by unfold mixture; ring

theorem solution_bound {e u v : ℝ} (he : e ≤ 1)
    (hu : 0 ≤ u) (hx : u ≤ 1) (hv : 0 ≤ v) (hy : v ≤ 1) (c : ℝ) :
    |mixture e c u-mixture e c v| ≤ 1-e := by
  rw [solution_common_cancels,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-e)]
  exact mul_le_of_le_one_right (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem solution_recover {e : ℝ} (he : e < 1) (c x : ℝ) :
    mixture e c ((x-e*c)/(1-e))=x := by
  unfold mixture
  rw [mul_div_cancel₀ _ (sub_pos.mpr he).ne']
  ring

theorem solution_nonunique :
    mixture (1/2) (1/2) 0 = mixture (1/4) (1/2) (1/6) ∧
    mixture (1/2) (1/2) 1 = mixture (1/4) (1/2) (5/6) ∧ (1:ℝ)/2 ≠ 1/4 := by
  norm_num [mixture]

theorem solution_full_overlap (c u v : ℝ) : mixture 1 c u = mixture 1 c v := by simp [mixture]

end BioProblems.Proofs.CrcSharedImmuneMixture
