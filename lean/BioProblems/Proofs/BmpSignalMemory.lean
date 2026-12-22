import BioProblems.Statements.BmpSignalMemory

noncomputable section
namespace BioProblems.Proofs.BmpSignalMemory
open BioProblems.Statements.BmpSignalMemory

theorem solution_recency (H a t : ℝ) (hH : 0<H) (ha : 0<a) (ht : 0<t) :
    Real.exp (-a*t)*pulse H a t < pulse H a t := by
  have h : Real.exp (-a*t)<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact mul_lt_of_lt_one_left (div_pos (mul_pos hH (sub_pos.mpr h)) ha) h

theorem solution_printed_ramp (t : ℝ) :
    HasDerivAt (fun u : ℝ => u*(1-Real.exp (-u)))
      ((1-Real.exp (-t))+t*Real.exp (-t)) t := by
  convert (hasDerivAt_id' t).mul (((hasDerivAt_id' t).neg.exp).const_sub 1) using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

theorem solution_repair_ramp (t : ℝ) :
    HasDerivAt (fun u : ℝ => u-1+Real.exp (-u))
      (t-(t-1+Real.exp (-t))) t := by
  convert ((hasDerivAt_id' t).sub_const 1).add (hasDerivAt_id' t).neg.exp using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

theorem solution_ramp_residual :
    (1-Real.exp (-1))+1*Real.exp (-1) ≠ 1-1*(1-Real.exp (-1)) := by
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

theorem solution_wrong_threshold : hill 0.3995 0.266 < 1/2 := by norm_num [hill]

theorem solution_half (k : ℝ) (hk : 0<k) : hill k k = 1/2 := by
  norm_num [hill, div_self hk.ne']

end BioProblems.Proofs.BmpSignalMemory
