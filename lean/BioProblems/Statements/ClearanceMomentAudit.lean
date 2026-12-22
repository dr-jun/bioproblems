import Mathlib

namespace BioProblems.Statements.ClearanceMomentAudit

/- PMC8635542 · Table 1 and metabolic stability half-life and intrinsic clearance formulas · https://pmc.ncbi.nlm.nih.gov/articles/PMC8635542/ -/
noncomputable def deltaSum (a b c : ℝ) := (a-b)^2+(a-c)^2+(b-c)^2

theorem nonvacuous : deltaSum 1 2 3 = 6 := by norm_num [deltaSum]

end BioProblems.Statements.ClearanceMomentAudit
