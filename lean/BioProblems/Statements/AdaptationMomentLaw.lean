import Mathlib

namespace BioProblems.Statements.AdaptationMomentLaw

/- PMC12204626, Eqs. 1–12 and 17, Figs. 2–7 and §§2–3 · https://doi.org/10.1371/journal.pcbi.1013202 -/
noncomputable def amplitude (k v n : ℝ) := k+k^2*v/n
theorem nonvacuous : amplitude 1 (1/2) 1 = 3/2 := by norm_num [amplitude]

end BioProblems.Statements.AdaptationMomentLaw
