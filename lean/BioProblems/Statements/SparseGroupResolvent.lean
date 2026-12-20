import Mathlib

/- C1–C4, gT2, varin1–varin2, u1sparsity, u2sparsity and projection in final theorem. Remark immediately after it asking whether every optimal control vanishes for sufficiently large kappa.
   https://arxiv.org/src/2104.09814 -/
namespace BioProblems.Statements.SparseGroupResolvent
noncomputable section

def Drop (c b g e : ℝ) := -c*g + b*e/2

def Small (c b g e : ℝ) : Prop :=
  0 ≤ c ∧ 0 < b ∧ 0 ≤ g ∧ 0 < e

theorem nonvacuous : Small 3 1 1 1 ∧ Drop 3 1 1 1 + 3*1 > 0 := by
  norm_num [Small, Drop]

end
end BioProblems.Statements.SparseGroupResolvent
