import Mathlib

namespace BioProblems.Statements.ClonogenicShoulder

/- PMC6636319 · Clonogenic assay, multitarget survival equation, Fig. 4, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6636319/ -/
noncomputable def tailLine (d n x : ℝ) := n*Real.exp (-x/d)
theorem nonvacuous : tailLine 1 1 0=1 := by simp [tailLine]

end BioProblems.Statements.ClonogenicShoulder
