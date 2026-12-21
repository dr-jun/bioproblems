import Mathlib

namespace BioProblems.Statements.OrganoidCryptEnergy

/- PMC11999871 · Fig. 2b, Extended Data Fig. 4, large lumen energy ΔF, Equb · https://pmc.ncbi.nlm.nih.gov/articles/PMC11999871/ -/
noncomputable def q (d c t : ℝ) := t-2*d*t^2-d*c
theorem nonvacuous : q (17/50) 1 0<0 ∧ 0<q (17/50) 1 (3/4) ∧ q (17/50) 1 1<0 := by norm_num [q]

end BioProblems.Statements.OrganoidCryptEnergy
