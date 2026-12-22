import BioProblems.Statements.TrialRatioCovariance

noncomputable section
namespace BioProblems.Proofs.TrialRatioCovariance
open BioProblems.Statements.TrialRatioCovariance

theorem solution_stage (l e r h : ℝ) (hl : 0<l) (he : 0<e) (hs : e+l≤1)
    (hh : 0≤h) (hr : h<r) : 0<l*r-l*(l*r+e*h) := by
  have h₁ := mul_nonneg (show 0≤1-e-l by linarith) (show 0≤r by linarith)
  have h₂ : 0<r-(l*r+e*h) := by nlinarith [mul_pos he (sub_pos.mpr hr)]
  nlinarith [mul_pos hl h₂]

theorem solution_positive (l p u v A B k : ℝ) (hl : 0<l) (hp : 0<p)
    (hu : 0≤u) (hv : 0≤v) (ha : 0≤A) (hb : 0<B) (hk : 0<k) :
    0 < joint l p u v A B k := by unfold joint; positivity

theorem solution_gradient (x y : ℝ) (hx : 0<x) :
    HasDerivAt (fun t => red t y) (y/x^2) x ∧
    HasDerivAt (fun t => red x t) (-1/x) y := by
  unfold red
  constructor
  · have e := (((hasDerivAt_const x y).div (hasDerivAt_id' x) hx.ne').const_sub 1)
    simpa [neg_div] using e
  · have e := ((hasDerivAt_id' y).div_const x).const_sub 1
    simpa [neg_div] using e

theorem solution_singularity (t : ℝ) (hu : t<1) (n : ℕ) :
    0 < (1-t)^n := by exact pow_pos (by linarith) n

theorem solution_exact_witness (v b : ℝ) (hv : 0<v) :
    (v*b^2-2*v*b+v=0 ↔ b=1) := by
  rw [show v*b^2-2*v*b+v=v*(b-1)^2 by ring,mul_eq_zero,or_iff_right hv.ne',sq_eq_zero_iff,sub_eq_zero]

theorem solution_sign_error :
    -(1/8:ℝ)/(1/2)^2 ≠ (1/8)/(1/2)^2 ∧ (1:ℝ)/(1/2) ≠ -1/(1/2) := by norm_num

theorem solution_double_negative (a b c d A B : ℝ) :
    (-a)*(-b)*A+(-c)*(-d)*B=a*b*A+c*d*B := by ring

theorem solution_variance (x y k : ℝ) (hx : 0<x) :
    spread x y k = y^2*(1-x)/x^3+k*y*(1-y)/x^2 := by
  unfold spread
  field_simp

theorem solution_wrong_factor :
    spread (1/2) (1/8) 1=1/2 ∧ (1/8:ℝ)/(1/2)^2*(1/2)*(1-1/2)+7/16≠1/2 := by
  norm_num [spread]

theorem solution_contour (n q d : ℝ) (hn : 0<n) : (n*d<q ↔ d<q/n) := by
  rw [lt_div_iff₀ hn,mul_comm]

theorem solution_contour_witness : (1:ℝ)<2 ∧ ¬ (4:ℝ)*1<2 := by norm_num

theorem solution_ols (v c b : ℝ) (hv : 0<v) :
    fit v c b - fit v c (c/v) = v*(b-c/v)^2 := by
  unfold fit
  field_simp
  ring

theorem solution_ols_unique (v c b : ℝ) (hv : 0<v) :
    fit v c b=fit v c (c/v) ↔ b=c/v := by
  rw [← sub_eq_zero,solution_ols _ _ _ hv,mul_eq_zero,or_iff_right hv.ne',sq_eq_zero_iff,sub_eq_zero]

theorem solution_no_information (b : ℝ) : fit 0 0 b=0 := by simp [fit]

theorem solution_bias (v c e a : ℝ) (hv : 0<v) (he : 0<v+e) :
    (c+a)/(v+e)-c/v=(a*v-c*e)/(v*(v+e)) ∧
      ((c+a)/(v+e)>c/v ↔ c*e<a*v) := by
  constructor
  · field_simp; ring
  · rw [gt_iff_lt,div_lt_div_iff₀ hv he]
    constructor <;> intro h <;> nlinarith

theorem solution_table :
    red (2/100) (17/1000)=3/20 ∧ red (2/100) (17/1000)≠1/8 ∧
    red (2/100) (175/10000)=1/8 ∧
    red (16/1000) (12/1000*(28/100)+17/1000*(714/1000))=251/8000 := by norm_num [red]

theorem solution_conditional_bias :
    (2/3:ℝ)*(1-1)+(1/3)*(1-1/2)=1/6 := by norm_num

end BioProblems.Proofs.TrialRatioCovariance
