import Mathlib

/- Equations (1)–(6), (18)–(29), (34)–(40).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5693401.1/PMC5693401.1.xml -/
namespace BioProblems.Statements.TumorTraceCompatibility
noncomputable section

open Filter
def Growth (a b w t : ℝ) := w * (a + b*t)

theorem nonvacuous : Growth 1 1 2 1 = 4 := by norm_num [Growth]

end
end BioProblems.Statements.TumorTraceCompatibility
