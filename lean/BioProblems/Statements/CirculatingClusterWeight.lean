import Mathlib

namespace BioProblems.Statements.CirculatingClusterWeight

/- PMC4369918 · Methods, predicted cluster viability, relative coordinates and motility · https://pmc.ncbi.nlm.nih.gov/articles/PMC4369918/ -/
noncomputable def viable (p : ℝ) (n : ℕ) := 1-(1-p)^n
theorem nonvacuous : viable (1/2) 2 = 3/4 ∧ viable (1/2) 3 = 7/8 ∧
    ((3/4:ℝ)+7/8)/2=13/16 ∧ (2*(3/4:ℝ)+3*(7/8))/5=33/40 := by norm_num [viable]

end BioProblems.Statements.CirculatingClusterWeight
