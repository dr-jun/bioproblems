import BioProblems.Statements.MetastasisDormancyClock

noncomputable section
namespace BioProblems.Proofs.MetastasisDormancyClock
open BioProblems.Statements.MetastasisDormancyClock

theorem solution_clock {b a : ℝ} (hb : 0<b) (ha : 0<a) (t c d l u v : ℝ) :
    logSize b a t c d l=logSize b a t c u v ↔ d+l=u+v := by
  simp only [logSize,mul_right_inj' hb.ne',sub_right_inj,Real.exp_injective.eq_iff,
    mul_right_inj' (neg_ne_zero.mpr ha.ne')]
  constructor <;> intro h <;> linarith
theorem solution_before {b a t c d l : ℝ} (hb : 0<b) (ha : 0<a) (h : t+c<d+l) :
    logSize b a t c d l < 0 := by
  exact mul_neg_of_pos_of_neg hb (sub_neg.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos_of_neg_of_neg (by linarith) (by linarith))))
theorem solution_offset {b a y : ℝ} (hb : 0<b) (ha : 0<a) (hy : y<b) :
    logSize b a 0 (-Real.log (1-y/b)/a) 0 0 = y := by
  have h : 0<1-y/b := sub_pos.mpr ((div_lt_one hb).2 hy)
  unfold logSize
  rw [zero_add,sub_zero,sub_zero,show -a*(-Real.log (1-y/b)/a)=Real.log (1-y/b) by field_simp,Real.exp_log h]
  field_simp
  ring

end BioProblems.Proofs.MetastasisDormancyClock
