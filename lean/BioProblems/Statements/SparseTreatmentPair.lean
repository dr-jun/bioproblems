import Mathlib

namespace BioProblems.Statements.SparseTreatmentPair

/- state equations, cost, costdue, costduebis, lumpi2, Some remarks on sparsity
   https://arxiv.org/src/2603.14960 -/

noncomputable def boxKKT (L U b k g u w : ℝ) : Prop :=
  |w| ≤ 1 ∧ w*u=|u| ∧ ∀ v ∈ Set.Icc L U, 0 ≤ (g+k*w+b*u)*(v-u)
theorem nonvacuous : boxKKT (-2) 2 1 1 (-2) 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro v _
  norm_num

end BioProblems.Statements.SparseTreatmentPair
