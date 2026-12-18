import BioProblems.Statements.ThermalImmuneJacobian

open BioProblems.Statements.ThermalImmuneJacobian

namespace BioProblems.Proofs.ThermalImmuneJacobian

noncomputable section

theorem solution_nullcline : TargetNullcline := by
  intro s r e m d x y he hm hx hy
  have hd : 0 < e+y := by positivity
  have hq : (2*m*x*y-L s r e m d x)^2 - disc s r e m d x =
      -(4*m*x)*(e+y)*F s r e m d x y := by
    unfold disc L F
    field_simp
    ring
  have hn : -(4*m*x)*(e+y) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) hd.ne'
  constructor
  · rw [← sub_eq_zero (a := (2*m*x*y-L s r e m d x)^2), hq, mul_eq_zero_iff_left hn]
  · have h : printedDisc s r e m d x - disc s r e m d x =
        4*m*x*(1+e)*(d*x-s) := by unfold printedDisc disc; ring
    rw [← sub_eq_zero, h, mul_eq_zero_iff_left (by positivity : 4*m*x*(1+e) ≠ 0), sub_eq_zero]

theorem solution_jacobian : TargetJac := by
  intro s r e m d x y hr he hx hy
  have hf : (fun X => F s r e m d X y) = fun X => s + j11 r e m d y * X := by
    funext X
    unfold F j11
    ring
  refine ⟨?_, sub_lt_self _ (by positivity), ?_⟩
  · rw [hf]
    simpa using (((hasDerivAt_id' x).const_mul (j11 r e m d y)).const_add s)
  · intro h
    have e1 := congrFun hf x
    change F s r e m d x y = s + j11 r e m d y*x at e1
    rw [eq_div_iff hx.ne']
    linarith

theorem solution_witness :
    disc 1 6 2 1 2 1 = 1 ∧ printedDisc 1 6 2 1 2 1 = 13 ∧
    j11 6 2 1 2 1 = -1 ∧ printedJ 6 2 1 2 1 1 = -7/3 := by
  norm_num [disc, printedDisc,L,j11,printedJ]

theorem solution_cubic (s r e m d a b y : ℝ) (ha : 0 < a) (he : 0 < e+y) :
    (e+y)/a * F s r e m d (a*(1-b*y)) y =
      m*b*y^3 - (m+b*(r-d-m*e))*y^2 +
      (r-d-m*e+d*b*e+s/a)*y + e*(s/a-d) := by
  unfold F
  field_simp
  ring

end

end BioProblems.Proofs.ThermalImmuneJacobian
