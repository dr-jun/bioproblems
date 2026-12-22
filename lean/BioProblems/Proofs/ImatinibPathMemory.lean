import BioProblems.Statements.ImatinibPathMemory
open BioProblems.Statements.ImatinibPathMemory

namespace BioProblems.Proofs.ImatinibPathMemory

/- arXiv:2504.14722 · TIS rate equation (eq:rate), Causes of REPPTIS sampling issues, Fig. S1 · https://arxiv.org/abs/2504.14722 -/
theorem solution_path_bias (f w v p q : ℝ) :
    rate f w p q - rate f v p q = f*(w-v)*(p-q) := by unfold rate; ring

theorem solution_agreement (f w v p q : ℝ) :
    rate f w p q = rate f v p q ↔ f = 0 ∨ w = v ∨ p = q := by
  rw [← sub_eq_zero, solution_path_bias]
  simp [sub_eq_zero, or_assoc]

theorem solution_confounding (w : ℝ) :
    rate 1 w 0 0 = 0 ∧ rate 1 w 0 1 = 1-w ∧ rate 1 1 0 0 = rate 1 1 0 1 := by
  simp [rate]

theorem solution_sharp (f w p q : ℝ) (hf : 0 ≤ f) (hw : w ≤ 1)
    (hq : 0 ≤ q) (hu : q ≤ 1) :
    rate f w p 0 ≤ rate f w p q ∧ rate f w p q ≤ rate f w p 1 ∧
    rate f w p 1 - rate f w p 0 = f*(1-w) := by
  have h := mul_nonneg hf (sub_nonneg.mpr hw)
  unfold rate
  refine ⟨?_, ?_, by ring⟩
  · nlinarith [mul_nonneg h hq]
  · nlinarith [mul_nonneg h (sub_nonneg.mpr hu)]

end BioProblems.Proofs.ImatinibPathMemory
