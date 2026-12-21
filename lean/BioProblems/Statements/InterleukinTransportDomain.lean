import Mathlib

namespace BioProblems.Statements.InterleukinTransportDomain

/- IL-21 PK model, displayed equations (1)–(3) and supporting model description
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3182868.1/PMC3182868.1.xml -/

noncomputable def flux (w a x : ℝ) := w*x/(1+a*x)
theorem nonvacuous : flux 1 1 1=1/2 := by norm_num [flux]

end BioProblems.Statements.InterleukinTransportDomain
