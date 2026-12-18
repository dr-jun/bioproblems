import BioProblems.Statements.TumorKernelDelayGap

open BioProblems.Statements.TumorKernelDelayGap

namespace BioProblems.Proofs.TumorKernelDelayGap

noncomputable section

open Real
open scoped ComplexConjugate

/-- (a₁,a₂,b₁,b₂,b₃,b₄)=(11/3,1,3,10,4,41/3) and L₀=(1,11/3).
The characteristic determinant vanishes at +1 inside the printed bound. -/
theorem solution_unstable :
    (10:ℝ)/3 < (41/3)/4 ∧ (41/3:ℝ)/4 < (11/3)/1 ∧
    (4*(11/3)-(41/3)*1:ℝ)/((11/3)*3-1*10) = 1 ∧
    (3*1*(11/3)-10*1-4*(11/3)+41/3:ℝ) = 0 ∧
    0 < log (11/8) ∧ oldBound 11 4 3 (log (11/8)) 0 ∧
    delta 11 4 10 3 (log (11/8)) 0 1 = 0 ∧ (0:ℝ) < (1:ℂ).re := by
  have hp : 0 < log (11/8) := log_pos (by norm_num)
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11/8)
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,hp,⟨by linarith,by linarith⟩,?_,by norm_num⟩
  have h : Complex.exp (↑(log (11/8))) = (11/8 : ℂ) := by
    rw [← Complex.ofReal_exp,exp_log (by norm_num : (0:ℝ) < 11/8)]
    norm_num
  norm_num [delta,Complex.exp_neg,h]

private theorem bounds (u w t : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    exp (-(u*t))*sin (w*t) ≤ w*t ∧
    exp (-(u*t))*(w*cos (w*t)-u*sin (w*t)) ≤ w := by
  have hwt := mul_nonneg hw ht
  have h : |sin (w*t)| ≤ |w*t| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hwt,abs_le] at h
  constructor
  · exact (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le).trans
      (mul_le_of_le_one_left hwt (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu ht))))
  · rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left h.1 hu,
      mul_le_mul_of_nonneg_left (cos_le_one (w*t)) hw,
      mul_le_mul_of_nonneg_right (add_one_le_exp (u*t)) hw]

theorem solution_gap : TargetGap := by
  intro A B C q s t hc ha hq hs ht hgap z hz
  have hA := hc.trans ha
  have upper (v : ℂ) (hu : 0 ≤ v.re) (hw : 0 ≤ v.im) (e : delta A B C q s t v = 0) : False := by
    rcases hw.eq_or_lt with hw0 | hw1
    · have h := congrArg Complex.re e
      simp [delta,pow_two,Complex.exp_re,Complex.exp_im,← hw0] at h
      have e₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(v.re*s))) hA.le
      have e₂ := mul_le_of_le_one_right (mul_nonneg hq.le hu)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu ht)))
      linarith only [ha,h,e₁,e₂,sq_nonneg v.re,mul_le_mul_of_nonneg_right hgap.le hu]
    · have h := congrArg Complex.im e
      simp [delta,pow_two,Complex.exp_re,Complex.exp_im] at h
      have e₁ := mul_le_mul_of_nonneg_left (bounds v.re v.im s hu hw hs).1 hA.le
      have e₂ := mul_le_mul_of_nonneg_left (bounds v.re v.im t hu hw ht).2 hq.le
      linarith only [h,e₁,e₂,mul_nonneg hu hw,mul_lt_mul_of_pos_right hgap hw1]
  intro e
  rcases le_total 0 z.im with hw | hw
  · exact upper z hz hw e
  · apply upper (conj z) (by simpa using hz) (by simpa using hw)
    simpa [delta,← Complex.exp_conj] using congrArg (fun v : ℂ => conj v) e

/-- An explicit growing solution (X,Y)=(exp r,-exp r) to (7) with the
parameters in the counterexample, including the delayed component. -/
theorem solution_mode (r : ℝ) :
    HasDerivAt exp (-1*(-exp r)) r ∧
    HasDerivAt (fun v => -exp v)
      (-10*exp r-4*(-exp r)+11*exp (r-log (11/8))+3*(-exp r)) r ∧
    r+1 ≤ exp r := by
  refine ⟨by simpa using hasDerivAt_exp r,?_,add_one_le_exp r⟩
  rw [exp_sub,exp_log (by norm_num : (0:ℝ) < 11/8)]
  convert! (hasDerivAt_exp r).neg using 1
  ring

end

end BioProblems.Proofs.TumorKernelDelayGap
