import BioProblems.Statements.MelanomaDiameterClock
open BioProblems.Statements.MelanomaDiameterClock

namespace BioProblems.Proofs.MelanomaDiameterClock

/- PMC8126291 · Determination of MGR and TDT, Fig. 1 and survival results · https://pmc.ncbi.nlm.nih.gov/articles/PMC8126291/ -/
theorem solution_threshold (x y t : ℝ) (ht : 0 < t) :
    3.9 < speed x y t ↔ 312*t < 2435*(y-x) := by
  unfold speed
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_measurement (x y t a b z : ℝ) (ht : 0 < t)
    (ha : |a| ≤ z) (hb : |b| ≤ z) :
    |speed (x+a) (y+b) t-speed x y t| ≤ 2*z/t*(487/16) := by
  have eq : speed (x+a) (y+b) t-speed x y t = (b-a)/t*(487/16) := by
    unfold speed
    ring
  rw [eq,abs_mul,abs_div,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<487/16)]
  have h : |b-a| ≤ 2*z := by linarith [abs_sub b a]
  gcongr

theorem solution_volume (x y : ℝ) (hx : 0 < x) :
    volume y / volume x = (y/x)^3 := by
  unfold volume
  have hp := Real.pi_pos
  field_simp

theorem solution_time (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log (volume y / volume x) = 3 * (Real.log y-Real.log x) := by
  rw [solution_volume x y hx,Real.log_pow,Real.log_div hy.ne' hx.ne']
  norm_num

theorem solution_reversal :
    speed 10 12 (487/16) < speed 100 105 (487/16) ∧
    volume 105 / volume 100 < volume 12 / volume 10 := by
  rw [solution_volume 100 105 (by norm_num),solution_volume 10 12 (by norm_num)]
  norm_num [speed]

theorem solution_direction (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d)
    (h : c*b < a*d) : c/d < a/b := (div_lt_div_iff₀ hd hb).mpr h

end BioProblems.Proofs.MelanomaDiameterClock
