import BioProblems.Statements.EpithelialAngell

namespace BioProblems.Proofs.EpithelialAngell
open BioProblems.Statements.EpithelialAngell

open Real

theorem solution_slope (g c x : ℝ) (hx : 0 < x) (hc : 0 < 1-c*x) :
    HasDerivAt (fun y => g*(log y-log (1-c*y))) (angellSlope g c x) x := by
  have d := ((hasDerivAt_id' x).const_mul c).const_sub (1:ℝ)
  convert! (((Real.hasDerivAt_log hx.ne').sub (d.log hc.ne')).const_mul g) using 1
  unfold angellSlope
  field_simp [hc.ne']
  linear_combination g * mul_inv_cancel₀ hc.ne'

theorem solution_curvature (g c x : ℝ) (hx : 0 < x) (hc : 0 < 1-c*x) :
    HasDerivAt (angellSlope g c) (g*(2*c*x-1)/(x*(1-c*x))^2) x := by
  have d := (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_mul c).const_sub (1:ℝ))
  convert! ((hasDerivAt_const x g).div d (mul_pos hx hc).ne') using 1
  simp only [Pi.mul_apply]
  ring

theorem solution_concavity (g c x : ℝ) (hg : 0 < g) (hx : 0 < x) (hc : 0 < 1-c*x) :
    g*(2*c*x-1)/(x*(1-c*x))^2 < 0 ↔ 2*c*x < 1 := by
  rw [div_lt_iff₀ (pow_pos (mul_pos hx hc) 2),zero_mul,← mul_zero g, mul_lt_mul_iff_right₀ hg,sub_neg]

theorem solution_intercept (T U a b c d : ℝ) (h : a ≠ b)
    (ht : T=c+d*a) (hu : U=c+d*b) :
    (T*b-U*a)/(b-a)=c ∧ (U-T)/(b-a)=d := by
  rw [div_eq_iff (sub_ne_zero.mpr h.symm),div_eq_iff (sub_ne_zero.mpr h.symm),ht,hu]
  constructor <;> ring

theorem solution_test (T U V a b w c d : ℝ)
    (ht : T=c+d*a) (hu : U=c+d*b) (hv : V=c+d*w) :
    (U-T)*(w-a)=(V-T)*(b-a) := by rw [ht,hu,hv];ring

end BioProblems.Proofs.EpithelialAngell
