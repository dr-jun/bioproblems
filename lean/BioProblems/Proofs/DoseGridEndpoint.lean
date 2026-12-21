import BioProblems.Statements.DoseGridEndpoint
open BioProblems.Statements.DoseGridEndpoint

namespace BioProblems.Proofs.DoseGridEndpoint

/- PMC8932137, Design methods 1, 2, 5 and 6, discussion of uniform support · https://doi.org/10.1002/pst.1955 -/
theorem solution_upper (a : ℝ) (h : a ≤ 1) : ¬admissible 1 a := not_lt.mpr h

theorem solution_posterior_shift (p q r s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) :
    p*r/(p*r+q*s) > p/(p+q) ↔ r > s := by
  rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro e
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (mul_pos hp hq).le]
  intro h
  nlinarith [mul_lt_mul_of_pos_left h (mul_pos hp hq)]

theorem solution_minimum_only (p q w : ℝ) (hw : 0 < w) :
    p*w/(p*w+q*w) = p/(p+q) := by
  rw [← add_mul, mul_div_mul_right _ _ hw.ne']

theorem solution_grid_trap (l u x : ℝ) (h : l < u) (k : u-l ≤ 4*(x-l)) :
    ¬admissible ((x-l)/(u-l)) (1/4) := by
  unfold admissible
  rw [not_lt, le_div_iff₀ (sub_pos.mpr h)]
  linarith

end BioProblems.Proofs.DoseGridEndpoint
