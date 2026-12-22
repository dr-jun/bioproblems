import Mathlib

namespace BioProblems.Statements.CoxWeightCounterlaw

/- PMC13621226 · General weights and corrected sandwich, Methods and Table 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13621226/ -/
noncomputable def cov (e h a b : ℝ) := h*((1-e)*a+e*b)/6
noncomputable def weightSlope (e h l a b : ℝ) :=
  e*(1-e)*((l/e-h/e^2)*e*a-(l/(1-e)+h/(1-e)^2)*(1-e)*b)/6
noncomputable def gap (e h l a b : ℝ) :=
  let u := weightSlope e h l a b
  (u^2+2*u*cov e h a b)/(e*(1-e))/(h/4)^2
theorem nonvacuous : ∃ e a b : ℝ, 0 < e ∧ e < 1 ∧ |a| < 1 ∧ |b| < 1 ∧
    cov e e a b = 0 ∧ weightSlope e e 1 a b ≠ 0 := by
  exact ⟨1/4,1/4,-3/4,by norm_num [cov,weightSlope]⟩

end BioProblems.Statements.CoxWeightCounterlaw
