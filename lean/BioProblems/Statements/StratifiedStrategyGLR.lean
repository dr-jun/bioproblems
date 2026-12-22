import Mathlib

namespace BioProblems.Statements.StratifiedStrategyGLR

/- PMC4296980 · Intersection and enriched nulls (1)–(3), GLR (4)–(8), adaptive randomisation (9)–(10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC4296980/ -/
theorem nonvacuous : ∃ p q w : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
    0 < w ∧ w < 1 ∧ p ≠ q ∧ w*(p-q)+(1-w)*(q-p)=0 :=
  ⟨3/4,1/4,1/2,by norm_num [Set.mem_Icc]⟩

end BioProblems.Statements.StratifiedStrategyGLR
