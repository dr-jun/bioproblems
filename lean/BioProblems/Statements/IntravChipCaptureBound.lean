import Mathlib

namespace BioProblems.Statements.IntravChipCaptureBound

/- PMC13389255 · Computer simulations for vessels and collection chamber, Results, Eq. for rcc, Fig. 1C · https://pmc.ncbi.nlm.nih.gov/articles/PMC13389255/ -/
noncomputable def capture (n c : ℝ) := n*c
theorem nonvacuous : capture 100 (1/2)=50 ∧ capture 200 (1/4)=50 := by norm_num [capture]

end BioProblems.Statements.IntravChipCaptureBound
