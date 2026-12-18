import BioProblems.Statements.ImmuneCriticalWedge

open BioProblems.Statements.ImmuneCriticalWedge

/- Eqs. (5)–(7), (25)–(27), Theorems 2, 8 and 9
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5676488.1/PMC5676488.1.xml -/
namespace BioProblems.Proofs.ImmuneCriticalWedge
noncomputable section

theorem solution_wedge (x y : ℝ) (h : x ≤ 1-3*y/2) (hy : 0 ≤ y) :
    y^2/2 ≤ tumor x y := by
  unfold tumor

  nlinarith [mul_le_mul_of_nonneg_left h hy]
theorem solution_inward (y : ℝ) (h : 0 < y) (b : y ≤ 1/10) :
    immune (1-3*y/2) y + 3*tumor (1-3*y/2) y/2 < 0 := by
  have he : (immune (1-3*y/2) y + 3*tumor (1-3*y/2) y/2)*(1+y) =
      y*(21*y^2+9*y-2)/4 := by
    unfold immune tumor
    field_simp
    ring
  have hp : 21*y^2+9*y-2 < 0 := by nlinarith
  apply neg_of_mul_neg_left _ (by linarith : (0:ℝ) ≤ 1+y)
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h hp) (by norm_num)
theorem solution_phase (z : ℝ) (b : 11 < z) (c : z < 12) :
    2*(z-10)+4*(-12) < 0 ∧ (z-10)*(-12)-8*z < 0 := by constructor <;> linarith
theorem solution_phase_correction (w C B D E u v : ℝ)
    (h : E*u+D*w*v=w^2-C) (k : D*w*u-E*v= -B*w) :
    (E^2+D^2*w^2)*u=E*(w^2-C)-D*B*w^2 ∧
    (E^2+D^2*w^2)*v=w*(D*(w^2-C)+B*E) := by
  constructor
  · linear_combination E*h + D*w*k
  · linear_combination D*w*h - E*k

end
end BioProblems.Proofs.ImmuneCriticalWedge
