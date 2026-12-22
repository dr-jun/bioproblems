import BioProblems.Statements.PeptomerReleaseKinetics

noncomputable section
namespace BioProblems.Proofs.PeptomerReleaseKinetics
open BioProblems.Statements.PeptomerReleaseKinetics

theorem solution_counter (k : ℝ) : literal 1 0 k 0 ≠ 1 := by norm_num [literal]
theorem solution_flat (a b k t : ℝ) : literal a b k t = b := by simp [literal]
theorem solution_corrected (a b k : ℝ) : decay a b k 0 = a := by simp [decay]
theorem solution_ode (a b k t : ℝ) :
    HasDerivAt (decay a b k) (-k*(decay a b k t-b)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-k)).exp.const_mul (a-b)).const_add b
  unfold decay
  convert h using 1 <;> first | rfl | ring
theorem solution_half (a b k : ℝ) (hk : 0 < k) :
    decay a b k (Real.log 2/k) = (a+b)/2 := by
  unfold decay
  rw [show -k*(Real.log 2/k) = -Real.log 2 by field_simp,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  ring
theorem solution_half_order (L a b : ℝ) (hl : 0<L) (ha : 0<a) (hab : a<b) :
    L/b < L/a := div_lt_div_of_pos_left hl ha hab
theorem solution_rate_reversal :
    Real.log 2 / 1476 < Real.log 2 / 1041 ∧
    Real.log 2 / 224 < Real.log 2 / 116 := by
  constructor <;> apply solution_half_order <;> first | exact Real.log_pos (by norm_num) | norm_num
theorem solution_identify (a b t k l : ℝ) (ha : b<a) (ht : 0<t)
    (h : decay a b k t = decay a b l t) : k=l := by
  unfold decay at h
  have hs := mul_left_cancel₀ (sub_ne_zero.mpr ha.ne') (add_left_cancel h)
  have hg := mul_right_cancel₀ ht.ne' (Real.exp_injective hs)
  exact neg_injective hg

end BioProblems.Proofs.PeptomerReleaseKinetics
