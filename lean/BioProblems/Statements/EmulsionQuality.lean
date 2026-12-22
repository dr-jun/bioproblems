import Mathlib

namespace BioProblems.Statements.EmulsionQuality

/- PMC6600169 · Eqs 1–3, Tables 10–11 and logistic regression methods · https://pmc-oa-opendata.s3.amazonaws.com/PMC6600169.1/PMC6600169.1.xml -/
noncomputable def cumulantIndex (b c : ℝ) := 2*c/b^2
theorem nonvacuous : cumulantIndex (-2) 1 = 1/2 := by norm_num [cumulantIndex]

end BioProblems.Statements.EmulsionQuality
