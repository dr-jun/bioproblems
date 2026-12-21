import BioProblems.Statements.StemBurstSeparation
open BioProblems.Statements.StemBurstSeparation

namespace BioProblems.Proofs.StemBurstSeparation

/- PMC4104113, ufd1, Figs 2, 4 and 5 · https://doi.org/10.1016/j.molcel.2014.06.029 -/
theorem solution_split (p u v s t : ℝ) :
    p*(s+u^2)+(1-p)*(t+v^2)-(p*u+(1-p)*v)^2 =
      p*s+(1-p)*t+spread p u v := by
  unfold spread
  ring

theorem solution_detect (p u v : ℝ) (h : 0<p) (g : p<1) :
    0 < spread p u v ↔ u ≠ v := by
  unfold spread
  rw [mul_pos_iff_of_pos_left (mul_pos h (sub_pos.mpr g)), sq_pos_iff, sub_ne_zero]

theorem solution_speed (a b t : ℝ) (ht : 0<t) :
    t*a/(t*a+t*b)=a/(a+b) := by
  rw [← mul_add, mul_div_mul_left _ _ ht.ne']

end BioProblems.Proofs.StemBurstSeparation
