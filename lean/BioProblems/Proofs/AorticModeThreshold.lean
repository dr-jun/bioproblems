import BioProblems.Statements.AorticModeThreshold
open BioProblems.Statements.AorticModeThreshold

namespace BioProblems.Proofs.AorticModeThreshold

/- Continuous model of the dorsal aorta, Eqs. (8)–(24), experimental comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8085226.1/PMC8085226.1.xml -/

theorem solution_exact (a b p m C : ℝ) (ha : 0 < a) (hb : 0 < b) (hm : 1 < m) :
    0 < planeMinor a b p m C ↔ threshold a b m C < p := by
  have h : 0 < m*(m-1)*(a+b) := by
    have : 0 < m := by linarith
    have : 0 < m-1 := by linarith
    positivity
  have hs : 0 < m-1 := by linarith
  have id : planeMinor a b p m C = m*(m-1)*(a+b)*(p-threshold a b m C) := by
    unfold planeMinor threshold
    field_simp
    ring
  rw [id, mul_pos_iff_of_pos_left h,sub_pos]

theorem solution_correction (a b m : ℝ) (ha : 0 < a) (hb : 0 < b) :
    threshold a b m 0 - (-(m-1)*b) = b^2*(m-1)/(a+b) := by
  unfold threshold
  rw [zero_div]
  field_simp
  ring

theorem solution_mode_choice (x y d C : ℝ) (hx : 0 < x) (h : x < y) :
    d*x+C/x ≤ d*y+C/y ↔ C ≤ d*x*y := by
  have hy : 0 < y := by linarith
  have h1 : 0 < y-x := sub_pos.mpr h
  have he : (d*y+C/y)-(d*x+C/x)=(y-x)*((d*x*y-C)/(x*y)) := by
    field_simp
    ring
  rw [← sub_nonneg,he,mul_nonneg_iff_of_pos_left h1, le_div_iff₀ (by positivity),zero_mul,sub_nonneg]

end BioProblems.Proofs.AorticModeThreshold
