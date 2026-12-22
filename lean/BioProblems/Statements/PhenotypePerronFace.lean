import Mathlib

namespace BioProblems.Statements.PhenotypePerronFace

/- arXiv 1311.6222, Theorem 1 and Appendix B, frequency equation · https://arxiv.org/abs/1311.6222 -/
noncomputable def simplex {ι : Type} [Fintype ι] (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

theorem nonvacuous : simplex (![0,1,0] : Fin 3 → ℝ) ∧
    (0:ℝ) + 0 ≠ 1 ∧ (1:ℝ) > 0 := by
  unfold simplex
  refine ⟨⟨?_, ?_⟩, by norm_num, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]

end BioProblems.Statements.PhenotypePerronFace
