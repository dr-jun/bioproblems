import BioProblems.Statements.WoundDiameterEllipse
open BioProblems.Statements.WoundDiameterEllipse

namespace BioProblems.Proofs.WoundDiameterEllipse

/- PMC8577841 · In vivo wound healing assay, day 6, and migration analyses · https://pmc.ncbi.nlm.nih.gov/articles/PMC8577841/ -/
theorem solution_diameters (s l : ℝ) : printed s l = 4 * oval s l := by
  unfold printed oval
  ring

theorem solution_strict (s l : ℝ) (hs : 0 < s) (hl : 0 < l) : oval s l < printed s l := by
  rw [solution_diameters]
  have h : 0 < oval s l := by unfold oval; positivity
  linarith

theorem solution_circle : printed 2 2 ≠ Real.pi ∧ oval 2 2 = Real.pi := by
  have hp := Real.pi_pos
  unfold printed oval
  constructor <;> linarith

theorem solution_cancel (s l u v : ℝ) :
    printed s l / printed u v = oval s l / oval u v := by
  rw [solution_diameters,solution_diameters,mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem solution_ratio (s l u v : ℝ) :
    oval s l ≤ oval u v ↔ s*l ≤ u*v := by
  unfold oval
  rw [mul_le_mul_iff_left₀ Real.pi_pos]
  constructor <;> intro h <;> nlinarith

end BioProblems.Proofs.WoundDiameterEllipse
