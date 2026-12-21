import Mathlib

namespace BioProblems.Statements.OralDoseHistory

/- PMC6363138, Methods, MDM and CIM, displayed equations 2–6 · https://doi.org/10.1002/psp4.12374 -/
def samples (g x a b : ℝ) := (x,a*x+b*g)
theorem nonvacuous : samples 3 1 2 1 = (1,5) := by norm_num [samples]

end BioProblems.Statements.OralDoseHistory
