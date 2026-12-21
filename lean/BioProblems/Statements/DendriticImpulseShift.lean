import Mathlib

namespace BioProblems.Statements.DendriticImpulseShift

/- PMC5585610 · Eqs. 1–13, Algorithms 1–2 and switching times · https://pmc.ncbi.nlm.nih.gov/articles/PMC5585610/ -/
noncomputable def jumpD (m e v : ℝ) := m*e*v
theorem nonvacuous : jumpD 2 (1/2) 3=3 := by norm_num [jumpD]

end BioProblems.Statements.DendriticImpulseShift
