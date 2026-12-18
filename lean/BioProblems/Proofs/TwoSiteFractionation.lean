import BioProblems.Statements.TwoSiteFractionation

open BioProblems.Statements.TwoSiteFractionation

/- Eqs. (1)–(10), Table 1, §2.3 and Fig. 4A–D
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6275030.1/PMC6275030.1.xml -/
namespace BioProblems.Proofs.TwoSiteFractionation
noncomputable section

theorem solution_preservation (c d i s p : ℝ) : jump c d i s p = c+d+i := by
  unfold jump
  ring

theorem solution_unique_bed {n x y : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : bed n x = bed n y) : x = y := by
  have e : n*(x-y)*(1+(x+y)/20) = 0 := by unfold bed at h; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (by positivity))).resolve_left hn.ne')

theorem solution_distinct_constraints : bed 5 12 > 60 ∧ bed 5 10 > 60 ∧ (4:ℝ)*13 < 60 := by
  norm_num [bed]

theorem solution_curvature {w r u h : ℝ} (hw : 0 < w) (hr : w ≤ r)
    (hu : u ≤ 4*w) (hh : 0 ≤ h) : u/r-h-2/(232/1000) < 0 := by
  have h : u/r ≤ 4 := (div_le_iff₀ (by linarith : 0 < r)).mpr (by linarith)
  linarith

theorem solution_recruitment (c d i w : ℝ) (h : c+d+i ≠ 0) :
    (1+w*i/(c+d+i))*(c+d+i) = c+d+i+w*i := by field_simp

end
end BioProblems.Proofs.TwoSiteFractionation
