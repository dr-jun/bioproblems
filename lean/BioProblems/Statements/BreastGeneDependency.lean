import Mathlib

namespace BioProblems.Statements.BreastGeneDependency

/- PMC8305788 · §§2.2–2.4, modified GeneRank Eq. (1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8305788/ -/
noncomputable def rankStep {ι : Type} [Fintype ι] (W : ι → ι → ℝ)
    (d : ℝ) (f r : ι → ℝ) (j : ι) := (1-d)*f j + d * ∑ i, W i j * r i
noncomputable def distance {ι : Type} [Fintype ι] (r s : ι → ℝ) := ∑ i, |r i-s i|

theorem nonvacuous : (0:ℝ) ≤ 85/100 ∧ (85:ℝ)/100 < 1 := by norm_num

end BioProblems.Statements.BreastGeneDependency
