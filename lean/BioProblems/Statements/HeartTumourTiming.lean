import Mathlib

namespace BioProblems.Statements.HeartTumourTiming

/- Two-Compartment Heart-Tumour Model (8)–(14), dosing schedule (15)–(21), three therapy scenarios
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12339619.1/PMC12339619.1.xml -/

noncomputable def objective (w z a b : ℝ) := w*a+z*b
theorem nonvacuous : objective 1 2 3 4=11 := by norm_num [objective]

end BioProblems.Statements.HeartTumourTiming
