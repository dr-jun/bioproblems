import BioProblems.Statements.AntibodyFoldBoundary
open BioProblems.Statements.AntibodyFoldBoundary

namespace BioProblems.Proofs.AntibodyFoldBoundary

/- arXiv:1006.5069 · System 1, Eq. 2, Table 1, bifurcation analysis lines 300–321, arXiv v1 · https://arxiv.org/abs/1006.5069 -/
theorem solution_discriminant (a e w p c : ℝ) :
    4*a*(balance a e w-p*c)=(a+e)^2-4*a*p*c-(2*a*w-(a-e))^2 := by
  unfold balance
  ring
theorem solution_fold (a e c p w : ℝ) (ha : 0 < a) :
    balance a e w = p*c ∧ a-e-2*a*w=0 ↔
    2*a*w=a-e ∧ 4*a*p*c=(a+e)^2 := by
  have h := solution_discriminant a e w p c
  constructor
  · rintro ⟨b,g⟩
    have t : 2*a*w=a-e := by linarith
    rw [b,t] at h
    exact ⟨t,by linarith⟩
  · rintro ⟨t,q⟩
    rw [t,q] at h
    refine ⟨?_,by linarith⟩
    have hz : 4*a*(balance a e w-p*c)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
theorem solution_misprint (w : ℝ) : balance 2 1 w ≠ 9 := by
  unfold balance
  nlinarith [sq_nonneg (4*w-1)]
theorem solution_determinant (a e p z w : ℝ) (hb : p*z=1-w) :
    (-(e+a*w))*(-w)-(-a*z)*(-p*w)=w*(e-a+2*a*w) := by
  linear_combination -a*w*hb
theorem solution_projection (a e : ℝ) (he : 0 < e) :
    -2+2*a/e=0 ↔ a=e := by
  field_simp
  constructor <;> intro h <;> linarith
theorem solution_hessian_erratum : (-2+2*(1:ℝ)/1) ≠ 2*(1+1/1) := by norm_num
theorem solution_mixed (z : ℝ) (h : 0 < z) : -z ≠ z := by linarith
theorem solution_jacobian (p a w : ℝ) (d : p ≠ a) (h : 0 < w) :
    -p*w ≠ -a*w := by
  intro g
  exact d (neg_injective (mul_right_cancel₀ h.ne' g))
theorem solution_scaling (B r b m u v x y : ℝ) (hr : 0 < r) (hb : 0 < b) (hm : 0 < m) :
    B/r*(u*x/b+v*y/m)=(B*u/(r*b))*x+(B*v/(r*m))*y := by
  field_simp
theorem solution_scaling_counter : ((1:ℝ)/2+2/2) ≠ 1+2 := by norm_num
theorem solution_growth (w : ℝ) : w*(1-w)+w ≤ 1 := by nlinarith [sq_nonneg (w-1)]
theorem solution_growth_sign : (1/2:ℝ)*(1-1/2) > -(1/2)*(1-1/2) := by norm_num
theorem solution_inner_fold (a e : ℝ) (ha : 0<a) (he : 0<e) :
    (0<(a-e)/(2*a) ∧ (a-e)/(2*a)<1) ↔ e<a := by
  rw [lt_div_iff₀ (by positivity : 0<2*a), div_lt_iff₀ (by positivity : 0<2*a)]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith
theorem solution_exchange (e c p : ℝ) (he : 0<e) (hc : 0<c) :
    1-p*(c/e)<0 ↔ e/c<p := by
  rw [← mul_div_assoc, div_lt_iff₀ hc, sub_neg,lt_div_iff₀ he, one_mul]
theorem solution_fold_left (k m : ℝ) (hm : 0 < m) (hk : 0<k) :
    -m*(k/m)+k=0 ∧ -m*(-k/m)+k≠0 := by
  constructor
  · field_simp
    ring
  · intro h
    field_simp at h
    linarith
theorem solution_fold_projection (a p w z e : ℝ) (hp : 0<p) (hw : 0<w) :
    (-(e+a*w)/(p*w))*(-z*w)=(e+a*w)*z/p ∧
    -2*a*(-p)=2*a*p ∧ -2*(-p)^2-2*p*(-p)=0 := by
  refine ⟨?_,by ring,by ring⟩
  field_simp
theorem solution_fold_sign (a p w z e : ℝ) (ha : 0<a) (hp : 0<p)
    (hw : 0<w) (hz : 0<z) (he : 0<e) : 0<(e+a*w)*z/p ∧ 2*a*p≠2*p ↔ a≠1 := by
  have h : 0<(e+a*w)*z/p := by positivity
  rw [and_iff_right h,ne_eq,ne_eq]
  apply not_congr
  constructor
  · intro g
    have hh : 2*p*(a-1)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
  · rintro rfl
    ring

end BioProblems.Proofs.AntibodyFoldBoundary
