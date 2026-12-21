import BioProblems.Statements.ElectrodeTumourAmbiguity
open BioProblems.Statements.ElectrodeTumourAmbiguity

namespace BioProblems.Proofs.ElectrodeTumourAmbiguity

/- Complete electrode model, control set V_R, costs J, I and K, rotation scheme and gradient theorem
   https://arxiv.org/src/2509.02050 -/

theorem solution_current (x : ℝ) (hx : 0<x) :
    (1/(1+1/x))=response x := by
  unfold response
  field_simp
  ring

theorem solution_contact_flux (S Z J U v : ℝ) (hz : 0<Z)
    (h : v+Z*S*J=U) : (U-v)/Z=S*J := by
  rw [div_eq_iff hz.ne']
  linarith

theorem solution_printed_current :
    ((1/3:ℝ) + (1/2)*2*(-(1/3)) = 0 ∧
    (2/3:ℝ) + (1/2)*2*(1/3) = 1 ∧
    (1-(2/3:ℝ))/(1/2) ≠ 1/3 ∧ (1-(2/3:ℝ))/(1/2) = 2*(1/3)) := by
  norm_num

theorem solution_nonconvex :
    (1:ℝ)<2 ∧ (2:ℝ)<3 ∧ (loss 1+loss 3)/2 < loss ((1+3)/2) := by
  norm_num [loss,response]

theorem solution_weak_power (a b u v : ℝ) :
    a*(1-u)+b*(-1-v)*
      (-1) - (a*(u-1)^2+b*(v+1)^2) = a*(1-u)*u+b*(-1-v)*v := by ring

theorem solution_rotation_rank (a b c d : ℝ) :
    a-b+c-d=0 → -a+b-c+d=0 := by intro h; linarith

theorem solution_known_voltage (u v A : ℝ) (hA : 0<A) (h : A*u=A*v) : u=v :=
  mul_left_cancel₀ hA.ne' h

end BioProblems.Proofs.ElectrodeTumourAmbiguity
