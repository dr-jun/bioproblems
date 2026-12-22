import Mathlib

namespace BioProblems.Statements.ElectrotaxisAdjointRepair

/- PMC11186957 · Eqs. (1)–(9), (14)–(45), speed and distance control · https://pmc.ncbi.nlm.nih.gov/articles/PMC11186957/ -/
noncomputable def signal (e : ℝ) := max e 0
theorem nonvacuous : signal (-1)=0 ∧ signal 1=1 := by norm_num [signal]

end BioProblems.Statements.ElectrotaxisAdjointRepair
