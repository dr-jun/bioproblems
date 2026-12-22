import Mathlib

namespace BioProblems.Statements.NeonatalExposureScale

/- PMC13120744 · Eqs. (9)–(16), Exposure–safety analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC13120744/ -/
noncomputable def areaPK (F D C : ℝ) := F*D/C
theorem nonvacuous : areaPK 1 1 (1/80)=80 := by norm_num [areaPK]

end BioProblems.Statements.NeonatalExposureScale
