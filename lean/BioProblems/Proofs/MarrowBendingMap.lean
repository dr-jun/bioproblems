import BioProblems.Statements.MarrowBendingMap

noncomputable section
namespace BioProblems.Proofs.MarrowBendingMap
open BioProblems.Statements.MarrowBendingMap

theorem solution_radius {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (r*x)/(r*Real.sin x) = 1 + bending x := by
  rw [mul_div_mul_left _ _ hr.ne']
  unfold bending
  ring

theorem solution_positive {x : ℝ} (hx : 0 < x) (hp : x < Real.pi) :
    0 < bending x := sub_pos.mpr ((one_lt_div (Real.sin_pos_of_pos_of_lt_pi hx hp)).mpr
      (Real.sin_lt hx))

theorem solution_deflection {L x : ℝ} (hx : 0 < x) (hp : x < Real.pi) :
    L/(2*Real.tan ((Real.pi-x)/2)) = displacement L x := by
  have he : (Real.pi-x)/2 = Real.pi/2-x/2 := by ring
  rw [he,Real.tan_pi_div_two_sub,displacement]
  have h : 0 < Real.tan (x/2) := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith) (by linarith)
  field_simp

theorem solution_derivative (x : ℝ) :
    HasDerivAt (fun t => Real.sin t-t*Real.cos t) (x*Real.sin x) x := by
  convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)) using 1
  all_goals first | rfl | ring

theorem solution_scale (L x k : ℝ) : displacement (k*L) x = k*displacement L x := by
  unfold displacement
  ring

end BioProblems.Proofs.MarrowBendingMap
