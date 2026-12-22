import BioProblems.Statements.FisherActivityClosure
open BioProblems.Statements.FisherActivityClosure

namespace BioProblems.Proofs.FisherActivityClosure

/- PMC6326591 · Eqs. (1)–(7), Theorem 1, Eqs. (18) and (20)–(25) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6326591/ -/
theorem solution_closure (D E L M K : ℝ) (hK : 0 < K) :
    (∀ u v X Y : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ K →
      two D E L M K u v X Y = flux D L K (u+v) (X+Y)) ↔ D=E ∧ L=M := by
  constructor
  · intro hf
    have h := hf 0 (K/2) 0 0 le_rfl (by linarith) (by linarith)
    have g := hf 0 (K/2) 0 1 le_rfl (by linarith) (by linarith)
    unfold two flux at h g
    have hc : 1-(0+K/2)/K=(1:ℝ)/2 := by field_simp; ring
    rw [hc] at h g
    refine ⟨by linarith, mul_right_cancel₀ hK.ne' ?_⟩
    linarith
  · rintro ⟨rfl,rfl⟩ u v X Y _ _ _
    unfold two flux
    ring

theorem solution_printed_initial :
    ((1/2:ℝ)*(1-1/2))/(1/2) ≠ 1 ∧
    ((1/2:ℝ)*(1-1/2))/((1/2)*(1-1/2))=1 := by norm_num

theorem solution_characteristic (g h J : ℝ) (gg : 0 < g) (hh : 0 < h)
    (hJ : J=h/g) : g/h*J=1 := by
  rw [hJ]
  field_simp

theorem solution_wronskian (c v w vp wp vpp wpp : ℝ)
    (hv : -c*vp=vpp+v*(1-w)) (hw : -c*wp=wpp+w*(1-w)) :
    vpp*w-v*wpp = -c*(vp*w-v*wp) := by
  linear_combination -w * hv + v * hw

theorem solution_phase_family (r : ℝ) :
    (1+Real.exp r)^2 = 4 ↔ r = 0 := by
  constructor
  · intro h
    have h' : Real.exp r = 1 := by nlinarith [Real.exp_pos r]
    simpa only [Real.log_exp, Real.log_one] using congrArg Real.log h'
  · rintro rfl
    norm_num

theorem solution_wave_residual (p : ℝ) (hp : 0 < p) :
    ((4*p^2-2*p)/(6*(1+p)^4)) - (10*p)/(6*(1+p)^3) +
    1/(1+p)^2*(1-1/(1+p)^2) = 0 := by
  field_simp
  ring

theorem solution_transport_balance (g h f dg v c vp vpp w : ℝ)
    (hg : 0 < h) (hv : -c*vp=vpp+v*(1-w)) :
    -(g*(f*dg*h)/h^2)*v + g/h*(-c*vp) + f*dg*(g/h*v) =
    g/h*vpp + g/h*v*(1-w) := by
  rw [hv]
  field_simp
  ring

theorem solution_transport_jacobian (g h : ℝ) (gg : 0 < g) (hh : 0 < h) :
    ∀ ρ : ℝ, ρ*(h/g) = 1 ↔ ρ = g/h := by
  intro ρ
  field_simp

end BioProblems.Proofs.FisherActivityClosure
