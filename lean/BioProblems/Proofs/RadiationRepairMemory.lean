import BioProblems.Statements.RadiationRepairMemory
open BioProblems.Statements.RadiationRepairMemory

namespace BioProblems.Proofs.RadiationRepairMemory

/- PMC5465389, Eqs 1a–9b and experimental protracted fractions · https://doi.org/10.1093/jrr/rrw110 -/
theorem solution_memory (x q r k b : ℝ) (hx : 0<x) (hq : 0<q) (hu : q<1)
    (hr : 0<r) (hv : r<1) (hk : 0<k) (hb : 0<b) :
    stepX (stepX x q k b) r k b = stepX x (q*r) k b := by
  have hq' := sub_pos.mpr hu
  have hr' := sub_pos.mpr hv
  have hqr : 0<1-q*r := by nlinarith
  unfold stepX
  field_simp
  ring
theorem solution_linear_error (x q k b : ℝ) (hx : 0<x) (hq : 0<q) (hu : q<1)
    (hk : 0<k) (hb : 0<b) : stepX x q k b < x*q := by
  have hp := sub_pos.mpr hu
  rw [stepX,div_lt_iff₀ (by positivity)]
  linarith [mul_pos (mul_pos hx hq) (mul_pos (mul_pos (show 0 < 2*b by positivity) hx) hp)]

end BioProblems.Proofs.RadiationRepairMemory
