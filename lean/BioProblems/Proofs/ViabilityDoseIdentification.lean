import BioProblems.Statements.ViabilityDoseIdentification
open BioProblems.Statements.ViabilityDoseIdentification

namespace BioProblems.Proofs.ViabilityDoseIdentification

/- In vitro PK/PD process and structural identifiability, Eqs. (1)–(7), Fig. 1
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10933606.1/PMC10933606.1.xml -/

theorem solution_absorption (L I r P a : ℝ)
    (h : 0<jet L I r P a) (hr : 0<r) (hl : 0<L) :
    curvature L I r P a * L/(2*jet L I r P a*r)=a := by
  unfold curvature
  field_simp

theorem solution_quadratic_unique (u v q h : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : u ≠ v)
    (e : q*u+h*u^2=0) (f : q*v+h*v^2=0) :
    q=0 ∧ h=0 := by
  have m : q+h*u=0 := by
    apply (mul_eq_zero.mp (show (q+h*u)*u=0 by linarith)).resolve_right hu
  have n : q+h*v=0 := by
    apply (mul_eq_zero.mp (show (q+h*v)*v=0 by linarith)).resolve_right hv
  have z := (mul_eq_zero.mp (show h*(u-v)=0 by linarith)).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨by simpa [z] using m, z⟩

theorem solution_balance (M C V W e a b : ℝ) (hV : 0<V) (hW : 0<W) :
    V*(-a*M+b*C*W/V)+W*(a*M*V/W-b*C)+e*C=e*C := by
  field_simp
  ring

theorem solution_correction (M C V W e a b : ℝ) (hV : 0<V) (hW : 0<W) :
    V*(-a*M+b*C*W/V)+W*(a*M*V/W-b*C-e*C/W)+e*C=0 := by
  field_simp
  ring

end BioProblems.Proofs.ViabilityDoseIdentification
