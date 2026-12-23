import Mathlib

namespace BioProblems.Statements.PancreaticTimingIdentification

/- PMC5265784 · Methods on RDI and OS, Results Figure 2 and timing strata · https://pmc.ncbi.nlm.nih.gov/articles/PMC5265784/ -/
noncomputable def effect (s r u v : ℝ) := (s+u-r-v)/134

theorem nonvacuous : ∃ s r : ℝ, 0 < s ∧ s < 90 ∧ 0 < r ∧ r < 44 ∧
    effect s r 0 90 < 0 ∧ 0 < effect s r 44 0 :=
  ⟨45,22,by norm_num [effect]⟩

end BioProblems.Statements.PancreaticTimingIdentification
