import BioProblems.Statements.AktSuppBalance
open BioProblems.Statements.AktSuppBalance

namespace BioProblems.Proofs.AktSuppBalance

/- PMC6354781, supplemental Tables S3–S4, reactions 6, 7, 17, 18 and species 9, 13, 15–17, 23, 31, 33, 34, 36 · https://doi.org/10.1016/j.isci.2019.01.015 -/
theorem solution_residual (u v w x y z j k a b c : ℝ) :
    balance u v w x y z j k a b c = (a-b)*c := by unfold balance; ring
theorem solution_correction (u v w x y z j k a b c : ℝ) (h : 0 < c) :
    balance u v w x y z j k a b c = 0 ↔ a=b := by
  rw [solution_residual,mul_eq_zero,or_iff_left h.ne',sub_eq_zero]
theorem solution_counter :
    balance 0 0 0 0 0 0 0 0 (1/10^9) 1 1 < 0 := by norm_num [balance]
theorem solution_smac (a b c : ℝ) : a*c-b*c=(a-b)*c ∧ a*c-a*c=0 ∧
    (2:ℝ)*1-1*1≠0 := by
  refine ⟨by ring,sub_self _,?_⟩
  norm_num

end BioProblems.Proofs.AktSuppBalance
