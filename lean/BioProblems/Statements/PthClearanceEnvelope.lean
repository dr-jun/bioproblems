import Mathlib

namespace BioProblems.Statements.PthClearanceEnvelope

/- PMC9289454 · Final population model, displayed V/F and CL/F, Tables 3–4 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9289454/ -/
noncomputable def expo (a h p : ℝ) := 22*(a+p)+35*h
theorem nonvacuous : expo 0 0 0 = 0 ∧ expo 0 0 1 = 22 := by norm_num [expo]

end BioProblems.Statements.PthClearanceEnvelope
