import Mathlib

namespace BioProblems.Statements.DuctalCopyEnergy

/- PMC4256017 · Cellular Potts model, e001 and e002, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4256017/ -/
noncomputable def penalty (v u e f L M : ℝ) := L*(v^2+u^2)+M*(e^2+f^2)
theorem nonvacuous : penalty 0 0 0 0 1 1 < penalty 1 (-1) 0 0 1 1 := by norm_num [penalty]

end BioProblems.Statements.DuctalCopyEnergy
