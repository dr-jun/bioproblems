import Mathlib

namespace BioProblems.Statements.FrontRoughnessForce

/- PMC8065107 · Results (1)–(2), Fig. 4, Supplement §8 pp.11–12 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8065107/ -/
noncomputable def corrected (K A A₀ G L T E : ℝ) :=
  K*(A-A₀)^2/2 + G*L^2/2 + T*E
noncomputable def printed (K A A₀ G L T E : ℝ) :=
  K*(A-A₀)^2/2 + G*L^0/2 + T*E

theorem nonvacuous : printed 1 1 1 2 1 1 1 = printed 1 1 1 2 2 1 1 ∧
    corrected 1 1 1 2 1 1 1 ≠ corrected 1 1 1 2 2 1 1 := by
  norm_num [printed,corrected]

end BioProblems.Statements.FrontRoughnessForce
