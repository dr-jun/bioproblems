import Mathlib

namespace BioProblems.Statements.PressorProbit

/- PMC8312548 · Statistical Analysis, Results, Table 1, Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8312548/ -/
def reaches (F : ℝ → ℝ) (a b d q : ℝ) := F (a + b*(40*d)) = q
theorem nonvacuous : ∃ d, reaches id (-1) 1 d (1/2) := ⟨3/80, by norm_num [reaches]⟩

end BioProblems.Statements.PressorProbit
