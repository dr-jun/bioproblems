import Mathlib

namespace BioProblems.Statements.StatinPhase

/- PMC12300459 · Tables 1–7, phase solubility Eqs 1–2 · https://pmc-oa-opendata.s3.amazonaws.com/PMC12300459.1/PMC12300459.1.xml -/
noncomputable def net (f r x : ℝ) := f*(1-x)-r*x
theorem nonvacuous : net 1 3 (1/4) = 0 := by norm_num [net]

end BioProblems.Statements.StatinPhase
