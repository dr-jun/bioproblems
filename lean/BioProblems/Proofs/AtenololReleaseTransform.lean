import BioProblems.Statements.AtenololReleaseTransform
open BioProblems.Statements.AtenololReleaseTransform

namespace BioProblems.Proofs.AtenololReleaseTransform

/- PMC9947108 · Eqs. (1)–(15), Appendix A · https://pmc.ncbi.nlm.nih.gov/articles/PMC9947108/ -/
theorem solution_sign (r h z : ℝ) (hh : h < 1) (hz : 0 < z) :
    0 ≤ release (-r/(1-h)) z ↔ r ≤ 0 := by
  rw [release,sub_nonneg,Real.exp_le_one_iff,neg_nonpos,
    mul_nonneg_iff_of_pos_right hz,le_div_iff₀ (by linarith : 0 < 1-h),zero_mul,
    neg_nonneg]
theorem solution_asymptote (a z : ℝ) : release a z < 1 := by
  unfold release
  exact sub_lt_self _ (Real.exp_pos _)
theorem solution_cumulative (a x y : ℝ) (ha : 0 < a) :
    release a x < release a y ↔ x < y := by
  unfold release
  rw [sub_lt_sub_iff_left,Real.exp_lt_exp,neg_lt_neg_iff,mul_lt_mul_iff_right₀ ha]
theorem solution_remaining (a z : ℝ) :
    (1-release a z)+release a z=1 ∧ 1-release a z=Real.exp (-(a*z)) := by
  unfold release
  constructor <;> ring
theorem solution_fit : (-(-45/100:ℝ))/(1-73/100)=5/3 ∧
    (1:ℝ)-73/100=27/100 ∧ release (5/3) 0 ≠ 1 := by norm_num [release]
theorem solution_zero_input (w : ℝ) (hw : 0 < w) : 0-w ≠ 0 ∧ 0-w*0=0 := by
  constructor <;> linarith
theorem solution_initial (m u w : ℝ) (hw : 0 < w) :
    u-w=u-w*m ↔ m=1 := by
  rw [sub_right_inj]
  constructor
  · intro h
    exact mul_left_cancel₀ hw.ne' (show w*m=w*1 by simpa using h.symm)
  · intro h
    rw [h,mul_one]
theorem solution_transform (q r d k w : ℝ) (hq : 0 < q) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (q+r+d*k^2)*transformed q r d k w=w ∧
    transformed q r d 0 w = w/(q+r) := by
  unfold transformed
  exact ⟨mul_div_cancel₀ _ (by positivity),by ring_nf⟩
theorem solution_spatial (q r d k w : ℝ) (hq : 0 < q) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    transformed q r d 0 w - transformed q r d k w =
      w*d*k^2/((q+r)*(q+r+d*k^2)) := by
  rw [(solution_transform q r d k w hq hr hd).2]
  unfold transformed
  field_simp
  ring

end BioProblems.Proofs.AtenololReleaseTransform
