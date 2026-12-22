import Mathlib

namespace BioProblems.Statements.MelanomaDiameterClock

/- PMC8126291 · Determination of MGR and TDT, Fig. 1 and survival results · https://pmc.ncbi.nlm.nih.gov/articles/PMC8126291/ -/
noncomputable def speed (old new t : ℝ) := (new-old)/t*(487/16)
noncomputable def volume (d : ℝ) := Real.pi*d^3/6

theorem nonvacuous : speed 10 13.9 (487/16) = 3.9 := by norm_num [speed]

end BioProblems.Statements.MelanomaDiameterClock
