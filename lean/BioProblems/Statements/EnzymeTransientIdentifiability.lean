import Mathlib

namespace BioProblems.Statements.EnzymeTransientIdentifiability

/- PMC7948456, Fig. 4, Table 1 footnote, Fig. 10 kinetic model · https://pmc.ncbi.nlm.nih.gov/articles/PMC7948456/ -/
noncomputable def inc (A q h v : ℝ) (n : ℕ) := A*(1-q)*q^n+h*v
theorem nonvacuous : inc 2 (1/2) 1 1 0=2 := by norm_num [inc]

end BioProblems.Statements.EnzymeTransientIdentifiability
