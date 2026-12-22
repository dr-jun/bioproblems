import BioProblems.Statements.TiltCrossover
open BioProblems.Statements.TiltCrossover

namespace BioProblems.Proofs.TiltCrossover

/- PMC13167261 · Methods, up-down and Statistical Analysis, Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13167261/ -/
theorem solution_supine : scan 10 supine = (12,148) ∧ supine.length = 40 := by decide

theorem solution_tilt : scan 10 tilt = (9,125) ∧ tilt.length = 40 := by decide

theorem solution_midpoint (x : ℝ) : (x / 20 + (x+1)/20)/2 = (2*x+1)/40 := by ring

theorem solution_estimates :
    (148:ℚ)/(40*12) = 37/120 ∧ (125:ℚ)/(40*9) = 25/72 ∧
    (25:ℚ)/72 - 37/120 = 7/180 ∧
    (37:ℚ)/120 > 305/1000 ∧ (25:ℚ)/72 > 335/1000 ∧
    (37:ℚ)/120 < 315/1000 ∧ (25:ℚ)/72 < 355/1000 := by norm_num

theorem solution_unique (n s y : ℝ) (hn : 0 < n) :
    n*y^2 - 2*s*y + s^2/n = 0 ↔ y = s/n := by
  have eq : n*y^2 - 2*s*y + s^2/n = n*(y-s/n)^2 := by field_simp; ring
  rw [eq, mul_eq_zero, or_iff_right (ne_of_gt hn), sq_eq_zero_iff, sub_eq_zero]

end BioProblems.Proofs.TiltCrossover
