import Mathlib

namespace BioProblems.Statements.SkinLipidOrientation

/- PMC9050718, Eq. (1), Fig. 4a–f, order parameter and free energy of extraction · https://pmc.ncbi.nlm.nih.gov/articles/PMC9050718/ -/
noncomputable def orientation (x : ℝ) := (3*x^2-1)/2
theorem nonvacuous : orientation 0= -1/2 := by norm_num [orientation]

end BioProblems.Statements.SkinLipidOrientation
