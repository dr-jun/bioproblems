import Mathlib

namespace BioProblems.Statements.WoundDiameterEllipse

/- PMC8577841 · In vivo wound healing assay, day 6, and migration analyses · https://pmc.ncbi.nlm.nih.gov/articles/PMC8577841/ -/
noncomputable def printed (s l : ℝ) := s*l*Real.pi
noncomputable def oval (s l : ℝ) := (s/2)*(l/2)*Real.pi
theorem nonvacuous : oval 2 2 = Real.pi := by norm_num [oval]

end BioProblems.Statements.WoundDiameterEllipse
