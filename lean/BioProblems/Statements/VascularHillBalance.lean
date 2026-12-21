import Mathlib

namespace BioProblems.Statements.VascularHillBalance

/- PMC6445957, Eq 1, Figs 4–5, Dll4 threshold and receptor transcription · https://doi.org/10.3389/fphys.2019.00288 -/
noncomputable def response (a x : ℝ) := (1/a+x)/(1+x)
theorem nonvacuous : response 2 0=1/2 := by norm_num [response]

end BioProblems.Statements.VascularHillBalance
