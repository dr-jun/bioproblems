import Mathlib

namespace BioProblems.Statements.HistoricalPlaceboRegion

/- PMC13527659 · Non-inferiority hypothesis and identifiability, (1)–(12) and Appendix A.1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13527659/ -/
noncomputable def gap (X H f d l : ℝ) := X+(1-f)*(1+l)*H-d
theorem nonvacuous : gap (1/2) (-2) (1/2) 0 (-1) = 1/2 ∧
    gap (1/2) (-2) (1/2) 0 0 = -1/2 := by norm_num [gap]

end BioProblems.Statements.HistoricalPlaceboRegion
