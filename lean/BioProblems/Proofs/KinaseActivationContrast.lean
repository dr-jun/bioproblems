import BioProblems.Statements.KinaseActivationContrast

noncomputable section
namespace BioProblems.Proofs.KinaseActivationContrast
open BioProblems.Statements.KinaseActivationContrast

theorem solution_cycle (a b c d : ℝ) : shift a b c d = (a-c)-(b-d) := by
  unfold shift
  ring
theorem solution_print_error (x y z w : ℝ)
    (hx : |x+794054| ≤ 1/2) (hy : |y+154894| ≤ 1/2)
    (hz : |z-304095| ≤ 1/2) (hw : |w+644844| ≤ 1/2) :
    x+y+z < w := by
  rw [abs_le] at *
  linarith
theorem solution_corrected :
    (-794054:ℝ)-154894+304095 = -644853 ∧
    energy (-644853) (-328557) 320124 - (-1294970) = 1436 := by norm_num [energy]
theorem solution_stability (x y e f : ℝ) (h : x+20 < y)
    (he : |e| ≤ 10) (hf : |f| ≤ 10) : x+e < y+f := by
  rw [abs_le] at *
  linarith
theorem solution_time_scale (a b t : ℝ) (ht : 0 < t) :
    t*a/(t*a+t*b) = a/(a+b) := by
  rw [← mul_add, mul_div_mul_left _ _ ht.ne']

end BioProblems.Proofs.KinaseActivationContrast
