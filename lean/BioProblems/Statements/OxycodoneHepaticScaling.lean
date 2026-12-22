import Mathlib

namespace BioProblems.Statements.OxycodoneHepaticScaling

/- PMC3251796 · Calculation of in vitro clearance, Prediction of hepatic plasma clearance, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3251796/ -/
noncomputable def clearance (x y : ℝ) := x*y/(x+y)
theorem nonvacuous : clearance (59/100) 1 = 59/159 := by norm_num [clearance]

end BioProblems.Statements.OxycodoneHepaticScaling
