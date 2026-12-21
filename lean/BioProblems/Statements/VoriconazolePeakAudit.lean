import Mathlib

namespace BioProblems.Statements.VoriconazolePeakAudit

/- PMC11573852 · Eqs. 1–6, model performance metrics and sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11573852/ -/
noncomputable def peakSlope (k a b x : ℝ) := k*a^2-b*(k*b+1)*x^2
theorem nonvacuous : peakSlope 1 2 1 1>0 ∧ peakSlope 1 2 1 2<0 := by norm_num [peakSlope]

end BioProblems.Statements.VoriconazolePeakAudit
