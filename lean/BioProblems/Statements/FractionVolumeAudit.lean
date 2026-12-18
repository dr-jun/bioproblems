import Mathlib

/- Methods and Models, MRV definition, Table 1, Figs. 2–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13632037.1/PMC13632037.1.xml -/
namespace BioProblems.Statements.FractionVolumeAudit
noncomputable section

def drop (v k g : ℝ) := v*g*(1-v/k)
theorem nonvacuous : drop 1 2 (1/2) = 1/4 := by norm_num [drop]

end
end BioProblems.Statements.FractionVolumeAudit
