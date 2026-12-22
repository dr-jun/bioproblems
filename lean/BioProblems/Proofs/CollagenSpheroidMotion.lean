import BioProblems.Statements.CollagenSpheroidMotion

noncomputable section
namespace BioProblems.Proofs.CollagenSpheroidMotion
open BioProblems.Statements.CollagenSpheroidMotion

theorem solution_quantile (x y : ℝ) (hx : 0 ≤ x) (h : x < y) :
    7*(y-x)/100 ≤ force y-force x ∧ force x < force y := by
  have hy : 0 < y := hx.trans_lt h
  have e : force y - force x - 7*(y-x)/100 =
      (y-x)*(156*(x^2+x*y+y^2)+327*(x+y))/100 := by unfold force; ring
  have g : 0 ≤ (y-x)*(156*(x^2+x*y+y^2)+327*(x+y))/100 := by
    have hxy : 0 < y-x := sub_pos.mpr h
    positivity
  constructor <;> linarith

theorem solution_viscosity (x u v : ℝ) (hx : 0 ≤ x) (hu : 0 < u) (h : u < v) :
    force x/v < force x/u := by
  exact div_lt_div_of_pos_left (by unfold force; positivity) hu h

theorem solution_pair_balance (a b d t : ℝ) (ht : 0 < t) :
    (a+d)/t+(b-d)/t=(a+b)/t := by field_simp; ring

theorem solution_radial_root (R A p q d : ℝ) (hr : 0 < R) (ha : 0 < A)
    (hd : 0 < q*A-p*R) :
    (p*(1-d/A)=q*(1-d/R) ↔ d=R*A*(q-p)/(q*A-p*R)) := by
  rw [eq_div_iff hd.ne']
  field_simp
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.CollagenSpheroidMotion
