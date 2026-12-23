import Mathlib

namespace BioProblems.Statements.PoseidonFourStrata

/- PMC11484735 · Survival extrapolation, Base-case analysis Table 1, scenario analysis Table S9 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11484735/ -/
def benefit (w q c : ℝ) := w*q-c

theorem nonvacuous : ∃ w : ℝ, 100000 ≤ w ∧ w ≤ 150000 ∧
    benefit w 0.88 133171 > benefit w 1.35 307168 := by
  exact ⟨150000, by norm_num [benefit]⟩

end BioProblems.Statements.PoseidonFourStrata
