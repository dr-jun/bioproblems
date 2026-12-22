import Mathlib

namespace BioProblems.Statements.RootStemTransport

/- PMC7044435, Methods, Boolean and continuous networks, SHR movement equations and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7044435/ -/
noncomputable def gate (q u : ℝ) := (q-u)/((q-1)*(1+q*u))
theorem nonvacuous : gate 2 (1/4)=7/6 := by norm_num [gate]

end BioProblems.Statements.RootStemTransport
