import Mathlib

namespace BioProblems.Statements.GemcitabineSynergyAudit

/- PMC3514173 · MTS assay, Combination Index Analysis and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3514173/ -/
noncomputable def viable (t c : ℝ) := 100*t/c
noncomputable def blocked (t c : ℝ) := 100*(c-t)/c
def interaction (x : ℚ) : ℤ := if x < 9/10 then -1 else if 11/10 < x then 1 else 0
theorem nonvacuous : viable 1 2 = blocked 1 2 := by norm_num [viable,blocked]

end BioProblems.Statements.GemcitabineSynergyAudit
