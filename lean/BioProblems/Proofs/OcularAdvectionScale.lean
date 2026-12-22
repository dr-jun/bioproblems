import BioProblems.Statements.OcularAdvectionScale
open BioProblems.Statements.OcularAdvectionScale

namespace BioProblems.Proofs.OcularAdvectionScale

/- PMC8790337 · Discussion, poroelastic relaxation time and Darcy speed · https://pmc.ncbi.nlm.nih.gov/articles/PMC8790337/ -/
theorem solution_cancel (r a f b : ℝ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    lengthScale r a f b = f*(r-a)^3/(a*r) := by
  unfold lengthScale delay
  field_simp

theorem solution_pressure (r a f x y : ℝ) (ha : 0 < a) (hf : 0 < f) (h : a < r)
    (hx : 0 < x) (hy : x < y) : delay r a f y < delay r a f x := by
  have := sub_pos.mpr h
  have hy' := hx.trans hy
  unfold delay
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left hy ha)

theorem solution_crossing (x y : ℝ) (h : x < y) (hy : y < 1) :
    (1-y)^3-y < (1-x)^3-x := by
  have hp := sub_pos.mpr hy
  have e := pow_le_pow_left₀ hp.le (show 1-y ≤ 1-x by linarith) 3
  linarith

theorem solution_reported :
    let b : ℝ := (84/10^9)*67000
    let w := delay (12/10) (23/100) 1 b
    705 < w ∧ w < 706 ∧ 33/10 < w * (b/(12/10)) ∧ w * (b/(12/10)) < 331/100 := by
  norm_num [delay]

end BioProblems.Proofs.OcularAdvectionScale
