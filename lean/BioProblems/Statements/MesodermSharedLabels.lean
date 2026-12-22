import Mathlib

namespace BioProblems.Statements.MesodermSharedLabels

/- PMC5052131 · Graphical and Statistical Analysis, Results Fig. 3 and lineage sharing analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC5052131/ -/
theorem nonvacuous : ∃ n p : ℝ, 0 < n ∧ 0 < p ∧ p ≤ 1 ∧ n*p^3=25/16 :=
  ⟨100,1/4,by norm_num⟩

end BioProblems.Statements.MesodermSharedLabels
