import Mathlib

namespace BioProblems.Statements.EsophagealCurveChoice

/- PMC12450808 · Methods ICER, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12450808/ -/
def loss (c q w : ℝ) := c-w*q

theorem nonvacuous : loss 67109 0.38 100000 = 29109 := by norm_num [loss]

end BioProblems.Statements.EsophagealCurveChoice
