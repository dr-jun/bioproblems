import Mathlib

namespace BioProblems.Statements.SurvivorMultiarmContrast

/- PMC13010473 · Assumptions 1–2, equations (1)–(5), Theorems 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13010473/ -/
noncomputable def score (e h p q m r : ℝ) := h*p*(m-r)/q+r*e
theorem nonvacuous : score (1/5) (2/5) (3/4) (3/4) 1 0 = 2/5 ∧
    score (1/5) (2/5) (3/4) (3/4) 1 0 ≠ 1/5 := by norm_num [score]

end BioProblems.Statements.SurvivorMultiarmContrast
