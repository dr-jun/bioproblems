import BioProblems.Statements.CollagenRelaxationSpectrum

noncomputable section
namespace BioProblems.Proofs.CollagenRelaxationSpectrum
open BioProblems.Statements.CollagenRelaxationSpectrum

theorem solution_moment (w a b : ℝ) :
    sample w a b 2 - (sample w a b 1)^2 = w*(1-w)*(a-b)^2 := by
  unfold sample
  ring
theorem solution_identification {w a b : ℝ} (hw : 0 < w) (hu : w < 1) :
    sample w a b 2 = (sample w a b 1)^2 ↔ a=b := by
  rw [← sub_eq_zero,solution_moment]
  have hp : w*(1-w) ≠ 0 := by exact ne_of_gt (mul_pos hw (by linarith))
  simp [hp,sub_eq_zero]
theorem solution_decay {w a b : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 1) (j : b ≤ 1) (i : ℕ) :
    sample w a b (i+1) ≤ sample w a b i := by
  simp only [sample,pow_succ]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h) hw)
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) j) (by linarith))
theorem solution_indistinguishable :
    sample (1/2) (1/4) (3/4) 0=1 ∧ sample (1/2) (1/4) (3/4) 1=1/2 ∧
    sample (1/2) (1/4) (3/4) 2=5/16 ∧ (5:ℝ)/16≠(1/2)^2 := by norm_num [sample]

end BioProblems.Proofs.CollagenRelaxationSpectrum
