import BioProblems.Statements.CoxWeightCounterlaw
open BioProblems.Statements.CoxWeightCounterlaw

namespace BioProblems.Proofs.CoxWeightCounterlaw

/- PMC13621226 · General weights and corrected sandwich, Methods and Table 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13621226/ -/
theorem solution_density (x z : ℝ) (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    0 < 1+x*(1/4)*z ∧ 0 < 1+x*(-3/4)*z := by
  have h := abs_le.mp (show |x*z| ≤ 1 from by
    rw [abs_mul]; exact (mul_le_mul hx hz (abs_nonneg _) zero_le_one).trans (by norm_num))
  constructor <;> linarith
theorem solution_derivative (e h l a b : ℝ) (he : 0 < e) (hu : e < 1) :
    weightSlope e h l a b = l*e*(1-e)*(a-b)/6 - cov e h a b := by
  have : 0 < 1-e := by linarith
  unfold weightSlope cov
  field_simp
  ring
theorem solution_contrast (e h l a b : ℝ) (he : 0 < e) (hu : e < 1) :
    gap e h l a b = ((l*e*(1-e)*(a-b)/6)^2 - (cov e h a b)^2)/(e*(1-e))/(h/4)^2 := by
  simp only [gap, solution_derivative e h l a b he hu]
  ring
theorem solution_counterexamples :
    gap (1/4) 1 0 (1/4) (-3/4) = 0 ∧
    gap (1/4) (1/4) 1 (1/4) (-3/4) = 4/3 ∧
    gap (1/4) (3/16) (1/2) (1/4) (-3/4) = 16/27 := by
  norm_num [gap,weightSlope,cov]

end BioProblems.Proofs.CoxWeightCounterlaw
