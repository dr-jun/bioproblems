import Mathlib

/- (CP), assumptions A1–A6 and C1–C3, full sparsity, pro1–pro2, coerc, growth, appendix.
   https://arxiv.org/src/2306.06389 -/
namespace BioProblems.Statements.SparseGrowthCone
noncomputable section

def Stationary (lo hi b k w x : ℝ) : Prop :=
  lo ≤ x ∧ x ≤ hi ∧ ∃ r : ℝ, -1 ≤ r ∧ r ≤ 1 ∧ r*x = |x| ∧
    ∀ y, lo ≤ y → y ≤ hi → 0 ≤ (w+b*x+k*r)*(y-x)

theorem nonvacuous : Stationary (-1) 1 1 1 1 0 := by
  refine ⟨by norm_num, by norm_num, -1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro y _ _
  norm_num

end
end BioProblems.Statements.SparseGrowthCone
