import Mathlib

namespace BioProblems.Statements.RadioembolizationVoxelBias

/- PMC11489031 · Activity quantification and Dosimetry algorithms, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11489031/ -/
noncomputable def calibrate (a total dose : ℝ) := dose/total*a
theorem nonvacuous : calibrate 2 5 10 = 4 := by norm_num [calibrate]

end BioProblems.Statements.RadioembolizationVoxelBias
