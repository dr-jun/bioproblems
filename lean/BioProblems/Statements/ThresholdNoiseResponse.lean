import Mathlib

namespace BioProblems.Statements.ThresholdNoiseResponse

/- PMC4982223 · Eqs. (2)–(7), (15)–(25), Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4982223/ -/
noncomputable def response (x : ℝ) : ℝ := if 0.8 < x then 1 else 0
noncomputable def spread (m d : ℝ) : ℝ := (response (m-d)+response (m+d))/2
noncomputable def varianceAt (d σ t : ℝ) : ℝ :=
  σ^2*(1-Real.exp (-2*d*t))/(2*d)
theorem nonvacuous : response 0.8 = 0 ∧ spread 0.8 0.2 = 1/2 := by
  norm_num [spread,response]

end BioProblems.Statements.ThresholdNoiseResponse
